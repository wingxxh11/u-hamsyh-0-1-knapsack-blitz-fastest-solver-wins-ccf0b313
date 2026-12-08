"""Exact 0/1 knapsack batch solver (fastest-solver bounty).

Reads a batch of knapsack cases and writes the exact optimum value for
each case.  Every case meets at least one of four bounds (small n*W,
small n*total-value, n <= 30, or everything fits), so the solver picks
per case the cheapest exact method:

* all-fit shortcut when the usable items fit together,
* equal-weight trimming (keep only the best floor(W/w) values per weight),
* a unified DP over capacities or over values (sign trick, one loop body),
* core reduction: sort by efficiency, take the LP (fractional) bound and
  a greedy lower bound, fix every item whose reduced cost cannot beat
  the lower bound, then solve the small remaining core exactly,
* meet-in-the-middle with dominance-pruned merge rounds and a
  two-pointer query for small cores (bounded-work attempt up to 44),
* a Pareto-frontier sweep with a work budget for larger cores.

Input/output contract: with two command-line arguments they name the
input and output files; otherwise the single file in /input is read
and the matching file in /output is written.
"""

import os
import sys


def dp_solve(items, cap):
    """Exact DP; items are (weight, value) pairs with weight, value >= 1.

    One loop body serves both orientations through a sign trick:
    capacity DP maximises value with steps (w, +v); value DP maximises
    negated weight with steps (v, -w) and reads off the largest value
    whose best (least) weight fits the capacity.
    """
    total_v = 0
    for _, v in items:
        total_v += v
    if cap <= total_v:
        steps = items
        size = cap
        by_value = False
    else:
        steps = [(v, -w) for w, v in items]
        size = total_v
        by_value = True
    neg = -10 ** 30
    dp = [0] + [neg] * size if by_value else [0] * (size + 1)
    for a, b in steps:
        dp[a:] = [x if x >= y + b else y + b for x, y in zip(dp[a:], dp)]
    if not by_value:
        return dp[cap]
    room = -cap
    for j in range(size, -1, -1):
        if dp[j] >= room:
            return j
    return 0


def _prune_sorted(merged):
    """Drop dominated pairs from a weight-sorted (weight, value) list."""
    out = []
    append = out.append
    best_v = -1
    last_w = -1
    for w, v in merged:
        if v > best_v:
            if w == last_w:
                out[-1] = (w, v)
            else:
                append((w, v))
                last_w = w
            best_v = v
    return out


def _enum_frontier(items, cap, budget):
    """All nondominated (weight, value) subset sums of items within cap.

    Merge rounds: each item doubles the list with a capacity-filtered
    shifted copy, the two sorted runs merge under Timsort, and a scan
    drops dominated pairs.  When pruning stops paying (two rounds
    keep over 90% of pairs) the enumeration switches to plain
    accumulation with a single sort and prune at the end.  Returns
    None when the work budget (subset keys touched) is exceeded, so
    the caller can fall back to DP.
    """
    cur = [(0, 0)]
    work = 0
    plain = False
    strikes = 0
    for wi, vi in items:
        shifted = [(w + wi, v + vi) for w, v in cur if w + wi <= cap]
        work += len(cur) + len(shifted)
        if work > budget:
            return None
        merged = cur + shifted
        if plain:
            cur = merged
            continue
        merged.sort()
        out = _prune_sorted(merged)
        if len(out) * 10 > len(merged) * 9:
            strikes += 1
            if strikes >= 2:
                plain = True
        else:
            strikes = 0
        cur = out
    if plain:
        cur.sort()
        cur = _prune_sorted(cur)
    return cur


def mitm_solve(items, cap, budget):
    """Meet in the middle; None when the enumeration budget runs out."""
    half = len(items) // 2
    left = _enum_frontier(items[:half], cap, budget)
    if left is None:
        return None
    right = _enum_frontier(items[half:], cap, budget)
    if right is None:
        return None
    best = 0
    p = 0
    rlen = len(right)
    for wa, va in reversed(left):
        limit = cap - wa
        while p + 1 < rlen and right[p + 1][0] <= limit:
            p += 1
        cand = va + right[p][1]
        if cand > best:
            best = cand
    return best


def pareto_solve(items, cap, budget):
    """Pareto-frontier sweep over all items; None past the work budget.

    The budget is checked with a projection (work so far scaled by the
    items remaining) so a frontier that will end too large aborts early
    instead of paying the full sweep before falling back to DP.
    """
    cur = [(0, 0)]
    work = 0
    total = len(items)
    for done, (wi, vi) in enumerate(items, 1):
        shifted = [(w + wi, v + vi) for w, v in cur if w + wi <= cap]
        work += len(cur) + len(shifted)
        if work > budget or (done >= 3 and work * total // done > budget):
            return None
        merged = cur + shifted
        merged.sort()
        cur = _prune_sorted(merged)
    return cur[-1][1]


def _lower_bound(order, cap, swaps=False):
    """Greedy lower bound in efficiency order, then cheap repairs.

    Greedy-skip (take whatever still fits) is improved by forcing the
    break item in and refilling.  With swaps=True, one-for-one swaps
    then trade a taken item near the break for a heavier untaken one
    of higher value; that pass costs more, so core reduction runs it
    only when the core stays large without it.
    """
    room = cap
    z = 0
    taken = [False] * len(order)
    for i, (w, v) in enumerate(order):
        if w <= room:
            room -= w
            z += v
            taken[i] = True
    pw = 0
    b = 0
    for w, v in order:
        if pw + w > cap:
            break
        pw += w
        b += 1
    if b < len(order) and order[b][0] <= cap:
        wb, vb = order[b]
        room_b = cap - wb
        z_b = vb
        taken_b = [False] * len(order)
        taken_b[b] = True
        for i, (w, v) in enumerate(order):
            if i != b and w <= room_b:
                room_b -= w
                z_b += v
                taken_b[i] = True
        if z_b > z:
            z = z_b
            taken = taken_b
            room = room_b
    if swaps:
        cand = [j for j in range(len(order)) if taken[j]][-40:]
        for i, (w, v) in enumerate(order):
            if taken[i]:
                continue
            if w <= room:
                taken[i] = True
                room -= w
                z += v
                continue
            need = w - room
            swap_j = -1
            swap_v = v
            for j in cand:
                if taken[j]:
                    wj, vj = order[j]
                    if wj >= need and vj < swap_v:
                        swap_j = j
                        swap_v = vj
            if swap_j >= 0:
                taken[swap_j] = False
                taken[i] = True
                room += order[swap_j][0] - w
                z += v - swap_v
    return z


def core_reduce(items, cap):
    """Fix items by reduced cost; return (fixed, core, core_cap, z).

    Items are sorted by decreasing efficiency v/w (float sort repaired
    to exact order by adjacent cross-multiplication).  With break item
    b, LP value L = pv + rem*vb/wb and lower bound z, a prefix item
    is fixed in when every solution without it scores <= z, and a
    suffix item is fixed out symmetrically; both tests are exact
    integer comparisons.  Fixing at <= z is safe because the caller
    answers max(z, fixed + core optimum): any solution beating z
    respects every fixing, and z itself is attainable.  Fixing then
    repeats on the shrinking core (its LP bound is tighter) until the
    core stops shrinking.
    """
    order = sorted(items, key=lambda p: p[1] / p[0], reverse=True)
    for i in range(1, len(order)):
        j = i
        while j > 0 and order[j][1] * order[j - 1][0] > order[j - 1][1] * order[j][0]:
            order[j], order[j - 1] = order[j - 1], order[j]
            j -= 1
    z = _lower_bound(order, cap)
    fixed_total, core, core_cap, z = _fix_rounds(order, cap, z)
    if len(core) > 30:
        z_swap = _lower_bound(order, cap, swaps=True)
        if z_swap > z:
            fixed_total, core, core_cap, z = _fix_rounds(order, cap, z_swap)
    return fixed_total, core, core_cap, z


def _fix_rounds(order, cap, z):
    """Repeated reduced-cost fixing on a shrinking core."""
    fixed_total = 0
    core = order
    core_cap = cap
    for _round in range(4):
        pw = 0
        pv = 0
        b = 0
        for w, v in core:
            if pw + w > core_cap:
                break
            pw += w
            pv += v
            b += 1
        if b >= len(core):
            return fixed_total + pv, [], 0, z
        wb, vb = core[b]
        rem = core_cap - pw
        z_core = z - fixed_total
        greedy_core = _lower_bound(core, core_cap)
        if greedy_core > z_core:
            z_core = greedy_core
            z = fixed_total + greedy_core
        new_core = []
        round_fixed = 0
        round_weight = 0
        for i, (w, v) in enumerate(core):
            if i < b:
                if (rem + w) * vb <= (z_core - pv + v) * wb:
                    round_fixed += v
                    round_weight += w
                    continue
            elif i > b:
                if (rem - w) * vb <= (z_core - pv - v) * wb:
                    continue
            new_core.append((w, v))
        fixed_total += round_fixed
        core_cap -= round_weight
        if len(new_core) == len(core):
            core = new_core
            break
        core = new_core
    return fixed_total, core, core_cap, z


def solve_core(core, cap):
    """Cheapest exact method for a reduced core."""
    n = len(core)
    if n == 0:
        return 0
    sum_w = 0
    sum_v = 0
    for w, v in core:
        sum_w += w
        sum_v += v
    if sum_w <= cap:
        return sum_v
    dense = n * (cap + 1)
    dense_v = n * (sum_v + 1)
    if dense_v < dense:
        dense = dense_v
    if n <= 30:
        budget = dense // 3 if dense <= 4000000 else 10 ** 18
        ans = mitm_solve(core, cap, budget)
        if ans is not None:
            return ans
        return dp_solve(core, cap)
    if n <= 44:
        ans = mitm_solve(core, cap, dense // 3)
        if ans is not None:
            return ans
    ans = pareto_solve(core, cap, dense // 5)
    if ans is not None:
        return ans
    return dp_solve(core, cap)


def trim_equal_weights(items, cap):
    """Keep only the best floor(cap/w) values of each weight w.

    Any feasible set uses at most floor(cap/w) items of weight w, and
    swapping its choices for the highest values of that weight never
    hurts, so the trimmed instance has the same optimum.  Applied
    only when it removes at least 40% of the items.
    """
    groups = {}
    for w, v in items:
        groups.setdefault(w, []).append(v)
    kept = 0
    for w, vs in groups.items():
        k = cap // w
        kept += k if k < len(vs) else len(vs)
    if kept * 5 >= len(items) * 3:
        return items
    out = []
    for w, vs in groups.items():
        k = cap // w
        if k >= len(vs):
            out.extend((w, v) for v in vs)
        else:
            vs.sort(reverse=True)
            out.extend((w, v) for v in vs[:k])
    return out


def solve_case(ws, vs, cap):
    """Exact optimum for one case from parallel weight/value lists."""
    if sum(ws) <= cap:
        return sum(vs)
    usable = [(w, v) for w, v in zip(ws, vs) if w <= cap and v > 0]
    if not usable:
        return 0
    sum_w = 0
    sum_v = 0
    for w, v in usable:
        sum_w += w
        sum_v += v
    if sum_w <= cap:
        return sum_v
    n = len(usable)
    if n * (cap + 1) <= 6000 or n * (sum_v + 1) <= 6000:
        return dp_solve(usable, cap)
    usable = trim_equal_weights(usable, cap)
    fixed_value, core, core_cap, z = core_reduce(usable, cap)
    ans = fixed_value + solve_core(core, core_cap)
    return ans if ans >= z else z


def solve_batch(nums):
    """Solve every case in a flat integer list; return answer lines."""
    answers = []
    i = 1
    cases = nums[0] if nums else 0
    for _ in range(cases):
        n = nums[i]
        cap = nums[i + 1]
        i += 2
        j = i + 2 * n
        ws = nums[i:j:2]
        vs = nums[i + 1:j:2]
        i = j
        answers.append(str(solve_case(ws, vs, cap)))
    return answers


def main():
    args = sys.argv[1:]
    if len(args) >= 2:
        in_path, out_path = args[0], args[1]
    elif len(args) == 1:
        in_path = args[0]
        out_path = in_path.rsplit(".", 1)[0] + ".out"
    else:
        names = [name for name in os.listdir("/input") if name.endswith(".in")]
        names.sort()
        in_path = "/input/" + names[0]
        out_path = "/output/" + names[0][:-3] + ".out"
    with open(in_path, "rb") as fh:
        data = fh.read()
    nums = list(map(int, data.split()))
    answers = solve_batch(nums)
    with open(out_path, "w") as fh:
        fh.write("\n".join(answers))
        if answers:
            fh.write("\n")


if __name__ == "__main__":
    main()
