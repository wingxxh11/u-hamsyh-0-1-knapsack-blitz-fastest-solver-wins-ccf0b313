"""Exact 0/1 knapsack batch solver (fastest-solver bounty).

Every case meets one of four bounds (small n*W, small n*total-value,
n <= 30, or everything fits), so the solver picks per case the
cheapest exact method: all-fit shortcut, equal-weight trimming, a
unified capacity/value DP (sign trick), core reduction by
reduced-cost fixing against the LP bound, and meet-in-the-middle
with dominance-pruned merge rounds chosen over DP by a cost model.
With two command-line arguments they name the input and output
files; otherwise the single file in /input is read and the matching
file in /output is written.
"""

import os
import sys
from itertools import accumulate
from operator import itemgetter

_first = itemgetter(0)
_second = itemgetter(1)


def dp_solve(items, cap):
    """Exact DP; items are (weight, value) pairs with weight, value >= 1.

    One loop body serves both orientations: capacity DP maximises
    value with steps (w, +v); value DP maximises negated weight with
    steps (v, -w) and reads off the largest fitting value.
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


SHIFT = 48
MASK = (1 << SHIFT) - 1


def _prune_keys(merged):
    """Drop dominated subset keys from a sorted packed-key list.

    A subset sum packs as (weight << SHIFT) | value; a case's total
    value is at most 20000 * 10**9 < 2**48, so value sums never
    carry into the weight field and keys sort by weight, then value.
    """
    out = []
    append = out.append
    best_v = -1
    last_w = -1
    for x in merged:
        v = x & MASK
        if v > best_v:
            w = x >> SHIFT
            if w == last_w:
                out[-1] = x
            else:
                append(x)
                last_w = w
            best_v = v
    return out


def _enum_frontier(items, cap, budget):
    """All nondominated subset sums of items within cap, as packed keys.

    Merge rounds: each item doubles the list with a capacity-filtered
    shifted copy (adding a constant keeps it sorted), Timsort merges
    the two sorted runs, and a scan drops dominated keys.  When
    pruning stops paying (two large rounds keep over 90% of keys)
    the scan is skipped and rounds only merge; the query reads
    prefix-maximum values off the sorted keys.  Returns None past
    the work budget (subset keys touched), for DP fallback.
    """
    cur = [0]
    work = 0
    plain = False
    strikes = 0
    for wi, vi in items:
        ki = (wi << SHIFT) | vi
        lim = ((cap - wi + 1) << SHIFT) - 1
        shifted = [x + ki for x in cur if x <= lim]
        work += len(cur) + len(shifted)
        if work > budget:
            return None
        merged = cur + shifted
        merged.sort()
        if plain:
            cur = merged
            continue
        out = _prune_keys(merged)
        if len(merged) >= 512 and len(out) * 10 > len(merged) * 9:
            strikes += 1
            if strikes >= 2:
                plain = True
        elif len(out) * 10 <= len(merged) * 9:
            strikes = 0
        cur = out
    return cur


def mitm_solve(items, cap, budget):
    """Meet in the middle; None when the enumeration budget runs out.

    Items are dealt heaviest-first into the two halves so both
    enumerations meet the capacity filter early and stay balanced.
    """
    by_weight = sorted(items, key=lambda p: p[0], reverse=True)
    left = _enum_frontier(by_weight[0::2], cap, budget)
    if left is None:
        return None
    right = _enum_frontier(by_weight[1::2], cap, budget)
    if right is None:
        return None
    best = 0
    p = 0
    rlen = len(right)
    rweights = [x >> SHIFT for x in right]
    rvalues = list(accumulate([x & MASK for x in right], max))
    for x in reversed(left):
        limit = cap - (x >> SHIFT)
        while p + 1 < rlen and rweights[p + 1] <= limit:
            p += 1
        cand = (x & MASK) + rvalues[p]
        if cand > best:
            best = cand
    return best


def _lower_bound(order, cap, swaps=False):
    """Greedy lower bound in efficiency order, then cheap repairs.

    Greedy-skip is improved by forcing the break item in and
    refilling.  With swaps=True, iterated one-for-one swaps and
    drop-one-refill passes near the break raise it further; core
    reduction runs that only when the core stays large without it.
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
        for _pass in range(3):
            improved = False
            cand = [j for j in range(len(order)) if taken[j]][-40:]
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
                    improved = True
            cand = [j for j in range(len(order)) if taken[j]][-40:]
            for j in cand:
                if not taken[j]:
                    continue
                wj, vj = order[j]
                room2 = room + wj
                z2 = z - vj
                taken2 = taken[:]
                taken2[j] = False
                for i, (w, v) in enumerate(order):
                    if not taken2[i] and w <= room2:
                        taken2[i] = True
                        room2 -= w
                        z2 += v
                if z2 > z:
                    z = z2
                    taken = taken2
                    room = room2
                    improved = True
            if not improved:
                break
    return z


def core_reduce(items, cap):
    """Fix items by reduced cost; return (fixed, core, core_cap, z).

    Items sort by decreasing efficiency v/w (float sort repaired to
    exact order by cross-multiplication).  With break item b, LP
    value L = pv + rem*vb/wb and lower bound z, a prefix item is
    fixed in when every solution without it scores < z + 1, a suffix
    item fixed out symmetrically; both tests are exact integer
    comparisons.  The caller answers max(z, fixed + core optimum):
    any solution beating z respects every fixing, and z is
    attainable.  Fixing repeats on the shrinking core until stable.
    """
    order = sorted(items, key=lambda p: p[1] / p[0], reverse=True)
    for i in range(1, len(order)):
        j = i
        while j > 0 and order[j][1] * order[j - 1][0] > order[j - 1][1] * order[j][0]:
            order[j], order[j - 1] = order[j - 1], order[j]
            j -= 1
    z = _lower_bound(order, cap)
    fixed_total, core, core_cap, z = _fix_rounds(order, cap, z)
    if len(core) > 24:
        z_swap = _lower_bound(order, cap, swaps=True)
        if z_swap > z:
            fixed_total, core, core_cap, z = _fix_rounds(order, cap, z_swap)
    if len(core) > 24 and 56 < len(order) <= 3000:
        z_win = _window_bound(order, cap)
        if z_win > z:
            fixed_total, core, core_cap, z = _fix_rounds(order, cap, z_win)
    return fixed_total, core, core_cap, z


def _window_bound(order, cap):
    """Lower bound from solving a break-neighbourhood window exactly.

    The window holds the smallest-reduced-cost items (break item
    included); prefix items outside it are taken, suffix items
    dropped, and the window is solved exactly with the remaining
    capacity.  On near-subset-sum instances this bound sits within
    a few units of the LP value, where fixing needs it to bite.
    """
    pw = 0
    b = 0
    for w, v in order:
        if pw + w > cap:
            break
        pw += w
        b += 1
    if b >= len(order):
        return sum(map(_second, order))
    wb, vb = order[b]
    ranked = []
    for i, (w, v) in enumerate(order):
        if i < b:
            rc = v * wb - w * vb
        elif i > b:
            rc = w * vb - v * wb
        else:
            rc = 0
        ranked.append((rc, i))
    ranked.sort()
    window_idx = set(i for _, i in ranked[:28])
    base_w = 0
    base_v = 0
    window = []
    for i, (w, v) in enumerate(order):
        if i in window_idx:
            window.append((w, v))
        elif i < b:
            base_w += w
            base_v += v
    return base_v + solve_core(window, cap - base_w)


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
                if (rem + w) * vb < (z_core + 1 - pv + v) * wb:
                    round_fixed += v
                    round_weight += w
                    continue
            elif i > b:
                if (rem - w) * vb < (z_core + 1 - pv - v) * wb:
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
    """Cheapest exact method for a reduced core, by a cost model.

    A DP cell costs roughly 48 ns and an enumeration key roughly
    120 ns.  Meet-in-the-middle runs when its estimated key count
    (half-size times the frontier bound min(2**half, cap + 1, total
    value + 1)) beats the DP cell count at that rate, or as a
    budgeted probe when DP is expensive; aborts fall back to DP.
    """
    n = len(core)
    if n == 0:
        return 0
    if n == 1:
        w, v = core[0]
        return v if w <= cap else 0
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
    half = n // 2
    bound = cap + 1
    if sum_v + 1 < bound:
        bound = sum_v + 1
    subsets = 1 << half
    if subsets < bound:
        bound = subsets
    work_est = 4 * half * bound
    if work_est * 5 < dense * 2:
        ans = mitm_solve(core, cap, max(work_est, 2048))
        if ans is not None:
            return ans
    elif dense > 60000:
        # The frontier bound overestimates correlated cores badly
        # (frontiers near 1000 against a cap bound near 8000), so
        # probe MITM with a budget whose waste stays under the DP
        # cost it might replace.
        budget = dense // 6
        if n <= 30 and dense > 600000:
            budget = 10 ** 18
        ans = mitm_solve(core, cap, budget)
        if ans is not None:
            return ans
    return dp_solve(core, cap)


def trim_equal_weights(items, cap):
    """Keep only the best floor(cap/w) values of each weight w.

    Any feasible set uses at most floor(cap/w) items of weight w,
    and swapping its choices for the highest values of that weight
    never hurts, so trimming keeps the same optimum.  Applied only
    when it removes at least 40% of the items.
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


def _grouped_items(ws, vs, cap):
    """Equal-weight trimming straight from parallel lists.

    For a small capacity the weight groups are list slots indexed by
    weight, which beats a dict pass over tens of thousands of items.
    Returns the trimmed (weight, value) items.
    """
    groups = [[] for _ in range(cap + 1)]
    for w, v in zip(ws, vs):
        if w <= cap and v > 0:
            groups[w].append(v)
    out = []
    for w in range(1, cap + 1):
        group = groups[w]
        if not group:
            continue
        k = cap // w
        if k >= len(group):
            out.extend((w, v) for v in group)
        else:
            group.sort(reverse=True)
            out.extend((w, v) for v in group[:k])
    return out


def solve_case(ws, vs, cap):
    """Exact optimum for one case from parallel weight/value lists."""
    if sum(ws) <= cap:
        return sum(vs)
    if cap >= 10 ** 9 and len(ws) >= 1000:
        if sum(w for w in ws if w <= cap) <= cap:
            return sum(v for w, v in zip(ws, vs) if w <= cap)
    if cap <= 512 and len(ws) >= 2000:
        usable = _grouped_items(ws, vs, cap)
        if not usable:
            return 0
        sum_v = sum(map(_second, usable))
        n = len(usable)
        if n * (cap + 1) <= 6000 or n * (sum_v + 1) <= 6000:
            return dp_solve(usable, cap)
        fixed_value, core, core_cap, z = core_reduce(usable, cap)
        ans = fixed_value + solve_core(core, core_cap)
        return ans if ans >= z else z
    usable = [(w, v) for w, v in zip(ws, vs) if w <= cap and v > 0]
    if not usable:
        return 0
    sum_w = sum(map(_first, usable))
    sum_v = sum(map(_second, usable))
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
    """Solve every case in a flat integer list; return answer lines.

    Tiny cases (the 1500-case small-random family) are solved inline
    on the flat list to avoid slice and call overhead per case.
    """
    answers = []
    append = answers.append
    shift = SHIFT
    mask = MASK
    i = 1
    cases = nums[0] if nums else 0
    for _ in range(cases):
        n = nums[i]
        cap = nums[i + 1]
        i += 2
        j = i + 2 * n
        if cap <= 96 and n <= 13:
            subs = [0]
            extend = subs.extend
            for k in range(i, j, 2):
                w = nums[k]
                v = nums[k + 1]
                if 1 <= w <= cap and v > 0:
                    ki = (w << shift) | v
                    lim = ((cap - w + 1) << shift) - 1
                    extend([x + ki for x in subs if x <= lim])
            append(str(max(x & mask for x in subs)))
        elif cap <= 96 and n <= 20:
            dp = [0] * (cap + 1)
            for k in range(i, j, 2):
                w = nums[k]
                v = nums[k + 1]
                if 1 <= w <= cap and v > 0:
                    dp[w:] = [x if x >= y + v else y + v for x, y in zip(dp[w:], dp)]
            append(str(dp[cap]))
        else:
            append(str(solve_case(nums[i:j:2], nums[i + 1:j:2], cap)))
        i = j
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
