# Exact 0/1 knapsack solver for a batch of cases.
#
# Strategy, cheapest first: tiny cases are settled inline;
# everything-fits cases return the value sum; the rest go through
# reduced-cost core reduction (efficiency order, greedy + swap
# lower bound, fix items that are in or out of every optimum) and
# the surviving core is handed to whichever exact engine the cost
# model rates cheapest: capacity/value DP, meet-in-the-middle
# over packed subset frontiers, a Pareto frontier pass, or a
# bitset when every item shares one efficiency ratio. Equal-
# weight groups are trimmed to the items that can still matter
# before any of that runs.
#
# Every expensive probe carries a deterministic work budget with
# an exact fallback behind it, so adversarial inputs cannot blow
# the time cap: a probe that would overrun simply declines and
# the guaranteed method answers instead.
#
# The heavy engines live in a deferred source block that is
# compiled on first use. Batches settled by the inline paths
# never pay that compile time, which matters because scoring is
# net CPU against a null program.

import gc
import os
import sys

gc.disable()
_bisect_right = None

# Cost-model rates, nanoseconds per counted operation, measured
# on the stress cores (DP cell 46, frontier key 35, join key
# 450, Pareto key 70, bitset limb 3). Dispatch only needs the
# ratios between methods, and a probe may waste at most its
# allotted share of the fallback's predicted cost.

_DEFERRED_SRC = r'''
def solve_dp(items, cap, total_value):
    # Classic DP over whichever axis is smaller. By capacity:
    # dp[x] = best value within weight x. By value: dp[x] =
    # least negative weight reaching value x, seeded with a
    # sentinel far below any real weight.
    if cap <= total_value:
        steps, size, by_value = items, cap, False
    else:
        steps = [(v, -w) for w, v in items]
        size, by_value = total_value, True
    if by_value:
        dp = [0] + [-1000000000000000000000000000000] * size
    else:
        dp = [0] * (size + 1)
    for a, b in steps:
        if a <= size:
            dp[a:] = [y + b if y + b > x else x
                      for x, y in zip(dp[a:], dp)]
    if not by_value:
        return dp[cap]
    return next((j for j in range(size, -1, -1) if dp[j] >= -cap), 0)


def enumerate_frontier(items, cap, shift, mask, budget, abort_ns,
                       always_prune=False):
    # All subset sums within cap as packed keys (weight << shift
    # | value), sorted, dominance-pruned. Returns (None, work)
    # when the work budget or the projected-completion abort
    # says this enumeration is not worth finishing.
    global _bisect_right
    if _bisect_right is None:
        from _bisect import bisect_right as _bisect_right
    find = _bisect_right
    cur = [0]
    work = 0
    strikes = 0
    unpruned = False
    remaining = len(items)
    for wi, vi in items:
        remaining -= 1
        key = (wi << shift) | vi
        limit = ((cap - wi + 1) << shift) - 1
        grown = [x + key for x in cur[:find(cur, limit)]]
        work += len(cur) + len(grown)
        if work > budget:
            return None, work
        cur.extend(grown)
        cur.sort()
        if not unpruned:
            kept = []
            append = kept.append
            best_value = -1
            last_weight = -1
            for x in cur:
                v = x & mask
                if v > best_value:
                    w = x >> shift
                    if w == last_weight:
                        kept[-1] = x
                    else:
                        append(x)
                        last_weight = w
                    best_value = v
            m = len(cur)
            if len(kept) * 10 > m * 9:
                # Pruning barely shrinks this frontier; after two
                # such rounds (or one big one) stop paying for it.
                if not always_prune and m >= 512:
                    strikes += 1
                    unpruned = strikes >= 2 or m >= 2048
            else:
                strikes = 0
            cur = kept
        if abort_ns is not None and (work + remaining * 2 * len(cur)) * 35 \
                + len(cur) * 450 > abort_ns:
            return None, work
    return cur, work


def solve_mitm(items, cap, shift, mask, budget, abort_ns):
    # Split heaviest-first so both halves stay balanced; the two
    # enumerations share one work budget.
    n = len(items)
    ranked = sorted(items, key=lambda p: p[0], reverse=True)
    if n >= 8:
        first_items, second_items = ranked[:n // 2], ranked[n // 2:]
    else:
        first_items, second_items = ranked[0::2], ranked[1::2]
    second, work = enumerate_frontier(
        second_items, cap, shift, mask, budget, abort_ns)
    if second is None:
        return None
    first, work = enumerate_frontier(
        first_items, cap, shift, mask, budget - work, abort_ns)
    if first is None:
        return None
    if len(first) > len(second):
        first, second = second, first
    # Prefix-max value over the second pool: best value at or
    # below each packed key.
    prefix_best = []
    append = prefix_best.append
    running = 0
    for x in second:
        v = x & mask
        if v > running:
            running = v
        append(running)
    if len(first) < 2048:
        # Small pools: a C bisect per key beats a Python sweep.
        # The 2048 cut was retuned from 512 on paired timings
        # (ratios 0.99-1.00 across the MITM families; 256 and
        # 1024 both measured worse).
        weights = [x >> shift for x in second]
        find = _bisect_right
        return max([(x & mask) + prefix_best[find(weights, cap - (x >> shift)) - 1]
                    for x in first])
    # Large pools: two-pointer merge. Both pools sort by packed
    # key (weight-major), so as the iterated weight grows the
    # partner pointer only walks down; the partner value is the
    # prefix-max at the pointer. Measured 0.80-0.93x of the
    # bisect join at pool sizes 15k-32k.
    best = 0
    j = len(second) - 1
    sec = second
    vals = prefix_best
    m = mask
    sh = shift
    for x in first:
        limit = ((cap - (x >> sh) + 1) << sh) - 1
        while j > 0 and sec[j] > limit:
            j -= 1
        cand = (x & m) + vals[j]
        if cand > best:
            best = cand
    return best


def core_shape(core, cap):
    n = len(core)
    sum_v = sum([v for _, v in core])
    sum_w = sum([w for w, _ in core])
    bound = min(cap, sum_v) + 1
    dense = n * bound
    half = (n + 1) // 2
    if half < 31:
        bound = min(bound, 1 << half)
    mitm_cost = bound * (4 * half * 35 + 450)
    cheapest = min(mitm_cost, 2 * n * bound * 70,
                   dense * 46 if dense <= 4_000_000 else mitm_cost)
    return sum_v, dense, bound, cheapest, sum_w


def greedy_bound(order, cap, with_swaps=False):
    # Fractional-free greedy fill in efficiency order, retried
    # from the break item, then (optionally) improved by 1-for-1
    # swaps against the last 40 taken items. Returns a valid
    # lower bound on the optimum.
    n = len(order)
    room, z, packed_w, break_at = cap, 0, 0, -1
    taken = [False] * n if with_swaps else None
    for i, (w, v) in enumerate(order):
        if break_at < 0:
            if packed_w + w > cap:
                break_at = i
            else:
                packed_w += w
        if w <= room:
            room -= w
            z += v
            if with_swaps:
                taken[i] = True
    if 0 <= break_at < n and order[break_at][0] <= cap:
        wb, vb = order[break_at]
        room_b, z_b = cap - wb, vb
        taken_b = [False] * n if with_swaps else None
        if with_swaps:
            taken_b[break_at] = True
        for i, (w, v) in enumerate(order):
            if i != break_at and w <= room_b:
                room_b -= w
                z_b += v
                if with_swaps:
                    taken_b[i] = True
        if z_b > z:
            z, taken, room = z_b, taken_b, room_b
    if with_swaps:
        for _round in range(3):
            improved = False
            recent = [j for j, t in enumerate(taken) if t][-40:]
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
                swap_j, swap_v = -1, v
                for j in recent:
                    if taken[j]:
                        wj, vj = order[j]
                        if wj >= need and vj < swap_v:
                            swap_j, swap_v = j, vj
                if swap_j >= 0:
                    taken[swap_j] = False
                    taken[i] = True
                    room += order[swap_j][0] - w
                    z += v - swap_v
                    improved = True
            if not improved:
                break
    return z


def reduce_core(items, cap):
    # Efficiency order (float sort repaired by exact cross-
    # multiplication), then fixing rounds; stronger bounds are
    # bought only when the surviving core still looks expensive.
    order = sorted(items, key=lambda p: p[1] / p[0], reverse=True)
    for i in range(1, len(order)):
        j = i
        while j > 0 and order[j][1] * order[j - 1][0] \
                > order[j - 1][1] * order[j][0]:
            order[j], order[j - 1] = order[j - 1], order[j]
            j -= 1
    z = greedy_bound(order, cap)
    fixed, core, core_cap, z = fix_rounds(order, cap, z)
    if len(core) > 24 and core_shape(core, core_cap)[3] > 4_000_000:
        z_swap = greedy_bound(order, cap, with_swaps=True)
        if z_swap > z:
            fixed, core, core_cap, z = fix_rounds(order, cap, z_swap)
    if len(core) > 24 and 56 < len(order) <= 3000:
        core_cost = core_shape(core, core_cap)[3]
        if core_cost > 6_000_000:
            z_window = window_bound(order, cap, core_cost)
            if z_window > z:
                fixed, core, core_cap, z = fix_rounds(order, cap, z_window)
    return fixed, core, core_cap, z


def window_bound(order, cap, core_cost):
    # Solve the 20 items nearest the break item exactly (by
    # reduced-cost distance) with everything before the break
    # item taken; a stronger bound when the window is cheap
    # relative to the whole core.
    packed_w = packed_v = 0
    for b, (w, v) in enumerate(order):
        if packed_w + w > cap:
            break
        packed_w += w
        packed_v += v
    else:
        return packed_v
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
    if core_shape(window, window_cap)[3] * 100 > core_cost * 25:
        return -1
    return base_v + solve_core(window, window_cap)


def fix_rounds(order, cap, z):
    # Reduced-cost fixing around the break item: items whose
    # reduced cost proves them in (or out) of every solution
    # beating the bound are fixed, then the round repeats on
    # the shrunken core with a refreshed bound.
    fixed_total, core, core_cap = 0, order, cap
    for round_no in range(4):
        packed_w = packed_v = 0
        for b, (w, v) in enumerate(core):
            if packed_w + w > core_cap:
                break
            packed_w += w
            packed_v += v
        else:
            return fixed_total + packed_v, [], 0, z
        wb, vb = core[b]
        room = core_cap - packed_w
        z_core = z - fixed_total
        if round_no:
            z_core = max(z_core, greedy_bound(core, core_cap))
            z = fixed_total + z_core
        kept = []
        round_fixed = round_weight = 0
        base = (z_core + 1 - packed_v) * wb
        for i, (w, v) in enumerate(core):
            if i < b and (room + w) * vb < base + v * wb:
                round_fixed += v
                round_weight += w
            elif i <= b or (room - w) * vb >= base - v * wb:
                kept.append((w, v))
        fixed_total += round_fixed
        core_cap -= round_weight
        unchanged = len(kept) == len(core)
        core = kept
        if unchanged:
            break
    return fixed_total, core, core_cap, z


def solve_core(core, cap):
    # Pick the exact engine by predicted cost; MITM probes are
    # budget-capped at a share of the guaranteed fallback.
    n = len(core)
    sum_v, dense, bound, _, sum_w = core_shape(core, cap)
    if sum_w <= cap:
        return sum_v
    half = (n + 1) // 2
    dp_ok = dense <= 4_000_000
    dp_cost = dense * 46
    mitm_cost = bound * (4 * half * 35 + 450)
    pareto_cost = 2 * n * bound * 70
    subset_bounded = half < 31 and (1 << half) <= bound
    bitset_cost = 3 * n * (cap // 30 + 1)
    bitset_ok = cap <= 8_000_000 and bitset_cost <= 120_000_000
    fallback_cost = min(mitm_cost, pareto_cost,
                        dp_cost if dp_ok else mitm_cost)
    shift = sum_v.bit_length() or 1
    mask = (1 << shift) - 1
    if bitset_ok and bitset_cost <= fallback_cost:
        w0, v0 = core[0]
        if all(v * w0 == w * v0 for w, v in core):
            bits, keep = 1, (1 << (cap + 1)) - 1
            for w, _ in core:
                bits = (bits | (bits << w)) & keep
            return (bits.bit_length() - 1) * v0 // w0
    full_budget = 8 * half * bound + 4096
    if dp_ok:
        if subset_bounded and mitm_cost <= dp_cost:
            ans = solve_mitm(core, cap, shift, mask, full_budget, None)
            if ans is not None:
                return ans
        elif dp_cost > 1_500_000 and half <= 25 \
                and mitm_cost <= 2 * dp_cost:
            ans = solve_mitm(core, cap, shift, mask,
                             dp_cost // 140 + 4096, dp_cost)
            if ans is not None:
                return ans
    else:
        pareto_budget = 2 * n * bound + 1024
        if mitm_cost <= pareto_cost:
            ans = solve_mitm(core, cap, shift, mask, full_budget, None)
            if ans is None:
                keys, _ = enumerate_frontier(core, cap, shift, mask,
                                             pareto_budget, None,
                                             always_prune=True)
                ans = None if keys is None else keys[-1] & mask
        else:
            keys, _ = enumerate_frontier(core, cap, shift, mask,
                                         pareto_budget, None,
                                         always_prune=True)
            ans = None if keys is None else keys[-1] & mask
            if ans is None:
                ans = solve_mitm(core, cap, shift, mask, full_budget, None)
        if ans is not None:
            return ans
    return solve_dp(core, cap, sum_v)


def trim_groups(pairs, cap):
    # An optimum uses at most cap//w items of weight w, and for
    # a fixed count the largest values dominate, so each weight
    # group keeps only its top cap//w values. A top-k selection
    # avoids sorting whole groups (measured ~3x faster on the
    # grouped shapes); all-equal groups skip selection entirely
    # because any k of them dominate equally.
    from heapq import nlargest
    out = []
    for w, vs in pairs:
        k = cap // w
        if k < len(vs):
            if vs.count(vs[0]) == len(vs):
                vs = vs[:k]
            elif k * 4 < len(vs):
                vs = nlargest(k, vs)
            else:
                vs = sorted(vs, reverse=True)[:k]
        out.extend([(w, v) for v in vs])
    return out


def trim_equal_weights(items, cap):
    # Grouping only pays when weights repeat a lot and the trim
    # would actually drop a good share of the items.
    if len({w for w, _ in items}) * 5 > len(items) * 3:
        return items
    groups = {}
    setdefault = groups.setdefault
    for w, v in items:
        setdefault(w, []).append(v)
    kept = sum(min(cap // w, len(vs)) for w, vs in groups.items())
    if kept * 5 >= len(items) * 3:
        return items
    return trim_groups(groups.items(), cap)


def grouped_items(ws, vs, cap):
    # Small-capacity, many-item cases bucket by weight during
    # the scan, then trim each bucket.
    groups = [[] for _ in range(cap + 1)]
    appends = [g.append for g in groups]
    for w, v in zip(ws, vs):
        if w <= cap and v > 0:
            appends[w](v)
    return trim_groups(((w, groups[w]) for w in range(1, cap + 1)
                        if groups[w]), cap)


def solve_case_rest(ws, vs, cap):
    grouped = cap <= 512 and len(ws) >= 2000
    if grouped:
        usable = grouped_items(ws, vs, cap)
    else:
        usable = [(w, v) for w, v in zip(ws, vs) if w <= cap and v > 0]
    if not usable:
        return 0
    sum_w = sum([w for w, _ in usable])
    sum_v = sum([v for _, v in usable])
    if sum_w <= cap:
        return sum_v
    n = len(usable)
    if n * (min(cap, sum_v) + 1) <= 6000:
        return solve_dp(usable, cap, sum_v)
    if not grouped:
        usable = trim_equal_weights(usable, cap)
    fixed_value, core, core_cap, z = reduce_core(usable, cap)
    return max(z, fixed_value + solve_core(core, core_cap))
'''


def _install():
    global _DEFERRED_SRC
    if _DEFERRED_SRC is not None:
        exec(_DEFERRED_SRC, globals())
        _DEFERRED_SRC = None


def solve_case(ws, vs, cap):
    if sum(ws) <= cap:
        return sum(vs)
    if cap >= 1000000000 and len(ws) >= 1000:
        if sum([w for w in ws if w <= cap]) <= cap:
            return sum([v for w, v in zip(ws, vs) if w <= cap])
    _install()
    return solve_case_rest(ws, vs, cap)


def solve_batch(nums):
    answers = []
    append = answers.append
    value_mask = (281474976710655).__and__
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
                        key = (w << 48) | v
                        limit = ((cap - w + 1) << 48) - 1
                        extend([x + key for x in subs if x <= limit])
                append(str(max(map(value_mask, subs))))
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
