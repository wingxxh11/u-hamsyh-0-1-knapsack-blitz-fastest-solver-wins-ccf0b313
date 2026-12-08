# Exact 0/1 knapsack batch solver: cheapest exact method per core
# (DP, MITM, bitset, Pareto) after reduced-cost core reduction,
# under deterministic work-budget guards with exact fallbacks.

import gc
import os
import sys

gc.disable()
bisect_right = None

# Calibrated rates in ns per counted operation (DP cell 46,
# enum key 35, join key 450, Pareto key 70, bitset limb 3),
# measured on the stress cores; dispatch needs only ratios.
# A probe may waste at most its share of the fallback's cost.
#
# Startup trim (v5.1): the core-solving functions below are
# compiled lazily on first use (_install, called from
# solve_case once a case passes the all-fit shortcuts), so
# batches solved entirely by the inline small-case path or the
# all-fit shortcuts never pay their compile time.  Semantics,
# dispatch, and guard budgets are unchanged; the deferred
# source is exec'd into this module's globals exactly once.

_DEFERRED = r'''
def dp_solve(items, cap, total_v):
    steps, size, by_value = (items, cap, False) if cap <= total_v \
        else ([(v, -w) for w, v in items], total_v, True)
    dp = [0] + [-1000000000000000000000000000000] * size \
        if by_value else [0] * (size + 1)
    for a, b in steps:
        if a <= size:
            dp[a:] = [y + b if y + b > x else x
                      for x, y in zip(dp[a:], dp)]
    return dp[cap] if not by_value else \
        next((j for j in range(size, -1, -1) if dp[j] >= -cap), 0)


def _enum_frontier(items, cap, shift, mask, budget, abort_ns,
                   prune_always=False):
    # Sorted packed subset keys within cap; returns (None, work)
    # past the hard budget or the projected-completion abort.
    global bisect_right
    if bisect_right is None:
        from _bisect import bisect_right
    cur = [0]
    work = strikes = 0
    plain = False
    find = bisect_right
    rem = len(items)
    for wi, vi in items:
        rem -= 1
        ki = (wi << shift) | vi
        lim = ((cap - wi + 1) << shift) - 1
        shifted = [x + ki for x in cur[:find(cur, lim)]]
        work += len(cur) + len(shifted)
        if work > budget:
            return None, work
        cur.extend(shifted)
        cur.sort()
        if not plain:
            out = []
            append = out.append
            best_v = last_w = -1
            for x in cur:
                v = x & mask
                if v > best_v:
                    w = x >> shift
                    if w == last_w:
                        out[-1] = x
                    else:
                        append(x)
                        last_w = w
                    best_v = v
            m = len(cur)
            if len(out) * 10 > m * 9:
                if not prune_always and m >= 512:
                    strikes += 1
                    plain = strikes >= 2 or m >= 2048
            else:
                strikes = 0
            cur = out
        if abort_ns is not None and (work + rem * 2 * len(cur)) * 35 \
                + len(cur) * 450 > abort_ns:
            return None, work
    return cur, work


def mitm_solve(items, cap, shift, mask, budget, abort_ns):
    # Heaviest half first; both enumerations share one budget.
    n = len(items)
    by_weight = sorted(items, key=lambda p: p[0], reverse=True)
    first_items, second_items = (by_weight[:n // 2], by_weight[n // 2:]) \
        if n >= 8 else (by_weight[0::2], by_weight[1::2])
    second, work = _enum_frontier(
        second_items, cap, shift, mask, budget, abort_ns)
    if second is None:
        return None
    first, work = _enum_frontier(
        first_items, cap, shift, mask, budget - work, abort_ns)
    if first is None:
        return None
    if len(first) > len(second):
        first, second = second, first
    weights = [x >> shift for x in second]
    values = []
    append = values.append
    best_v = 0
    for x in second:
        v = x & mask
        if v > best_v:
            best_v = v
        append(best_v)
    find = bisect_right
    return max([(x & mask) + values[find(weights, cap - (x >> shift)) - 1]
                for x in first])


def _core_shape(core, cap):
    n = len(core)
    sum_v = sum([v for _, v in core])
    bound_f = min(cap, sum_v) + 1
    dense = n * bound_f
    half = (n + 1) // 2
    if half < 31:
        bound_f = min(bound_f, 1 << half)
    mitm_pred = bound_f * (4 * half * 35 + 450)
    pred = min(mitm_pred, 2 * n * bound_f * 70,
               dense * 46 if dense <= 4_000_000 else mitm_pred)
    return sum_v, dense, bound_f, pred


def _lower_bound(order, cap, swaps=False):
    n = len(order)
    room, z, pw, b = cap, 0, 0, -1
    taken = [False] * n if swaps else None
    for i, (w, v) in enumerate(order):
        if b < 0:
            if pw + w > cap:
                b = i
            else:
                pw += w
        if w <= room:
            room -= w
            z += v
            if swaps:
                taken[i] = True
    if 0 <= b < n and order[b][0] <= cap:
        wb, vb = order[b]
        room_b, z_b = cap - wb, vb
        taken_b = [False] * n if swaps else None
        if swaps:
            taken_b[b] = True
        for i, (w, v) in enumerate(order):
            if i != b and w <= room_b:
                room_b -= w
                z_b += v
                if swaps:
                    taken_b[i] = True
        if z_b > z:
            z, taken, room = z_b, taken_b, room_b
    if swaps:
        for _pass in range(3):
            improved = False
            cand = [j for j, t in enumerate(taken) if t][-40:]
            for i, (w, v) in enumerate(order):
                if taken[i]:
                    continue
                if w <= room:
                    taken[i] = True
                    room -= w
                    z += v
                    improved = True
                    continue
                need = w - room
                sj, sv = -1, v
                for j in cand:
                    if taken[j]:
                        wj, vj = order[j]
                        if wj >= need and vj < sv:
                            sj, sv = j, vj
                if sj >= 0:
                    taken[sj] = False
                    taken[i] = True
                    room += order[sj][0] - w
                    z += v - sv
                    improved = True
            if not improved:
                break
    return z


def core_reduce(items, cap):
    order = sorted(items, key=lambda p: p[1] / p[0], reverse=True)
    for i in range(1, len(order)):
        j = i
        while j > 0 and order[j][1] * order[j - 1][0] \
                > order[j - 1][1] * order[j][0]:
            order[j], order[j - 1] = order[j - 1], order[j]
            j -= 1
    z = _lower_bound(order, cap)
    fixed_total, core, core_cap, z = _fix_rounds(order, cap, z)
    if len(core) > 24 and _core_shape(core, core_cap)[3] > 4_000_000:
        z_swap = _lower_bound(order, cap, swaps=True)
        if z_swap > z:
            fixed_total, core, core_cap, z = _fix_rounds(order, cap, z_swap)
    if len(core) > 24 and 56 < len(order) <= 3000:
        core_pred = _core_shape(core, core_cap)[3]
        if core_pred > 6_000_000:
            z_win = _window_bound(order, cap, core_pred)
            if z_win > z:
                fixed_total, core, core_cap, z = _fix_rounds(order, cap, z_win)
    return fixed_total, core, core_cap, z


def _window_bound(order, cap, core_pred):
    pw = pv = 0
    for b, (w, v) in enumerate(order):
        if pw + w > cap:
            break
        pw += w
        pv += v
    else:
        return pv
    wb, vb = order[b]
    ranked = sorted([(abs(v * wb - w * vb), i)
                     for i, (w, v) in enumerate(order)])
    window_idx = {i for _, i in ranked[:20]}
    base_w = base_v = 0
    window = []
    for i, (w, v) in enumerate(order):
        if i in window_idx:
            window.append((w, v))
        elif i < b:
            base_w += w
            base_v += v
    window_cap = cap - base_w
    if _core_shape(window, window_cap)[3] * 100 > core_pred * 25:
        return -1
    return base_v + solve_core(window, window_cap)


def _fix_rounds(order, cap, z):
    fixed_total, core, core_cap = 0, order, cap
    for _round in range(4):
        pw = pv = 0
        for b, (w, v) in enumerate(core):
            if pw + w > core_cap:
                break
            pw += w
            pv += v
        else:
            return fixed_total + pv, [], 0, z
        wb, vb = core[b]
        rem = core_cap - pw
        z_core = z - fixed_total
        if _round:
            z_core = max(z_core, _lower_bound(core, core_cap))
            z = fixed_total + z_core
        new_core = []
        round_fixed = round_weight = 0
        base = (z_core + 1 - pv) * wb
        for i, (w, v) in enumerate(core):
            if i < b and (rem + w) * vb < base + v * wb:
                round_fixed += v
                round_weight += w
            elif i <= b or (rem - w) * vb >= base - v * wb:
                new_core.append((w, v))
        fixed_total += round_fixed
        core_cap -= round_weight
        same = len(new_core) == len(core)
        core = new_core
        if same:
            break
    return fixed_total, core, core_cap, z


def solve_core(core, cap):
    # Predicted wall times choose the method; probes are capped at
    # a share of the bound-guaranteed fallback's predicted cost.
    n = len(core)
    sum_v, dense, bound_f, _ = _core_shape(core, cap)
    if sum([w for w, _ in core]) <= cap:
        return sum_v
    half = (n + 1) // 2
    dp_feasible = dense <= 4_000_000
    dp_pred = dense * 46
    mitm_pred = bound_f * (4 * half * 35 + 450)
    pareto_pred = 2 * n * bound_f * 70
    subset_limited = half < 31 and (1 << half) <= bound_f
    bitset_pred = 3 * n * (cap // 30 + 1)
    bitset_feasible = cap <= 8_000_000 and bitset_pred <= 120_000_000
    fallback_pred = min(mitm_pred, pareto_pred,
                        dp_pred if dp_feasible else mitm_pred)
    shift = sum_v.bit_length() or 1
    mask = (1 << shift) - 1
    if bitset_feasible and bitset_pred <= fallback_pred:
        w0, v0 = core[0]
        if all(v * w0 == w * v0 for w, v in core):
            bits, keep = 1, (1 << (cap + 1)) - 1
            for w, _ in core:
                bits = (bits | (bits << w)) & keep
            return (bits.bit_length() - 1) * v0 // w0
    full = 8 * half * bound_f + 4096
    if dp_feasible:
        if subset_limited and mitm_pred <= dp_pred:
            ans = mitm_solve(core, cap, shift, mask, full, None)
            if ans is not None:
                return ans
        elif dp_pred > 1_500_000 and half <= 25 \
                and mitm_pred <= 2 * dp_pred:
            ans = mitm_solve(core, cap, shift, mask,
                             dp_pred // 140 + 4096, dp_pred)
            if ans is not None:
                return ans
    else:
        pareto_budget = 2 * n * bound_f + 1024
        if mitm_pred <= pareto_pred:
            ans = mitm_solve(core, cap, shift, mask, full, None)
            if ans is None:
                keys, _ = _enum_frontier(core, cap, shift, mask,
                                         pareto_budget, None,
                                         prune_always=True)
                ans = None if keys is None else keys[-1] & mask
        else:
            keys, _ = _enum_frontier(core, cap, shift, mask,
                                     pareto_budget, None,
                                     prune_always=True)
            ans = None if keys is None else keys[-1] & mask
            if ans is None:
                ans = mitm_solve(core, cap, shift, mask, full, None)
        if ans is not None:
            return ans
    return dp_solve(core, cap, sum_v)


def _trim_groups(pairs, cap):
    out = []
    for w, vs in pairs:
        k = cap // w
        if k < len(vs):
            vs.sort(reverse=True)
            vs = vs[:k]
        out.extend([(w, v) for v in vs])
    return out


def trim_equal_weights(items, cap):
    if len({w for w, _ in items}) * 5 > len(items) * 3:
        return items
    groups = {}
    setdefault = groups.setdefault
    for w, v in items:
        setdefault(w, []).append(v)
    kept = sum(min(cap // w, len(vs)) for w, vs in groups.items())
    if kept * 5 >= len(items) * 3:
        return items
    return _trim_groups(groups.items(), cap)


def _grouped_items(ws, vs, cap):
    groups = [[] for _ in range(cap + 1)]
    appends = [g.append for g in groups]
    for w, v in zip(ws, vs):
        if w <= cap and v > 0:
            appends[w](v)
    return _trim_groups(((w, groups[w]) for w in range(1, cap + 1)
                         if groups[w]), cap)


def _solve_case_rest(ws, vs, cap):
    grouped = cap <= 512 and len(ws) >= 2000
    usable = _grouped_items(ws, vs, cap) if grouped else \
        [(w, v) for w, v in zip(ws, vs) if w <= cap and v > 0]
    if not usable:
        return 0
    sum_w = sum([w for w, _ in usable])
    sum_v = sum([v for _, v in usable])
    if sum_w <= cap:
        return sum_v
    n = len(usable)
    if n * (min(cap, sum_v) + 1) <= 6000:
        return dp_solve(usable, cap, sum_v)
    if not grouped:
        usable = trim_equal_weights(usable, cap)
    fixed_value, core, core_cap, z = core_reduce(usable, cap)
    return max(z, fixed_value + solve_core(core, core_cap))
'''


def _install():
    global _DEFERRED
    if _DEFERRED is not None:
        exec(_DEFERRED, globals())
        _DEFERRED = None


def solve_case(ws, vs, cap):
    if sum(ws) <= cap:
        return sum(vs)
    if cap >= 1000000000 and len(ws) >= 1000:
        if sum([w for w in ws if w <= cap]) <= cap:
            return sum([v for w, v in zip(ws, vs) if w <= cap])
    _install()
    return _solve_case_rest(ws, vs, cap)


def solve_batch(nums):
    answers = []
    append = answers.append
    and_mask = (281474976710655).__and__
    i = 1
    cases = nums[0] if nums else 0
    for _ in range(cases):
        n, cap = nums[i], nums[i + 1]
        i += 2
        j = i + 2 * n
        if cap <= 96 and n <= 20:
            if n <= 10:
                subs = [0]
                extend = subs.extend
                for k in range(i, j, 2):
                    w, v = nums[k], nums[k + 1]
                    if 1 <= w <= cap and v > 0:
                        ki = (w << 48) | v
                        lim = ((cap - w + 1) << 48) - 1
                        extend([x + ki for x in subs if x <= lim])
                append(str(max(map(and_mask, subs))))
            else:
                dp = [0] * (cap + 1)
                for k in range(i, j, 2):
                    w, v = nums[k], nums[k + 1]
                    if 1 <= w <= cap and v > 0:
                        dp[w:] = [y + v if y + v > x else x
                                  for x, y in zip(dp[w:], dp)]
                append(str(dp[cap]))
        else:
            append(str(solve_case(nums[i:j:2], nums[i + 1:j:2], cap)))
        i = j
    return answers


def main():
    args = sys.argv[1:]
    if len(args) >= 2:
        in_path, out_path = args[:2]
    elif args:
        in_path = args[0]
        out_path = in_path.rsplit(".", 1)[0] + ".out"
    else:
        names = sorted(n for n in os.listdir("/input") if n.endswith(".in"))
        in_path = "/input/" + names[0]
        out_path = "/output/" + names[0][:-3] + ".out"
    nums = list(map(int, open(in_path, "rb").read().split()))
    answers = solve_batch(nums)
    open(out_path, "w").write("\n".join(answers) + ("\n" if answers else ""))


if __name__ == "__main__":
    main()
