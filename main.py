import sys
import os
from operator import add, itemgetter, mul, ge
from itertools import repeat, accumulate
from bisect import bisect_right, bisect_left

MASK = (1 << 45) - 1
SH = 45
GET0 = itemgetter(0)
GET1 = itemgetter(1)


def mitm_small(items, W):
    # tuple meet-in-the-middle for n <= 20, subsets pruned by capacity
    n = len(items)
    h = n // 2
    a = [(0, 0)]
    for wt, val in items[:h]:
        a += [(w + wt, v + val) for w, v in a if w + wt <= W]
    b = [(0, 0)]
    for wt, val in items[h:]:
        b += [(w + wt, v + val) for w, v in b if w + wt <= W]
    b.sort()
    bw = []
    bv = []
    best = -1
    for w, v in b:
        if v > best:
            best = v
            bw.append(w)
            bv.append(v)
    ans = 0
    br = bisect_right
    for w, v in a:
        tot = v + bv[br(bw, W - w) - 1]
        if tot > ans:
            ans = tot
    return ans


def enum_merge_prune(part, W):
    # subset keys (weight << 45 | value), kept sorted by merge-sorting each
    # doubling round (timsort merges the two sorted runs in C), subsets over
    # capacity dropped after every round
    LIM = (W << SH) | MASK
    keys = [0]
    br = bisect_right
    for wt, val in part:
        d = (wt << SH) | val
        keys += list(map(add, keys, repeat(d)))
        keys.sort()
        del keys[br(keys, LIM):]
    return keys


def mitm_packed(items, W):
    n = len(items)
    h = n // 2
    bk = enum_merge_prune(items[h:], W)
    bw = []
    bv = []
    best = -1
    aw_ = bw.append
    av_ = bv.append
    m = MASK
    for k in bk:
        v = k & m
        if v > best:
            best = v
            aw_(k >> SH)
            av_(v)
    ak = enum_merge_prune(items[:h], W)
    ans = 0
    j = len(bw) - 1
    for k in ak:
        lim = W - (k >> SH)
        while bw[j] > lim:
            j -= 1
        tot = (k & m) + bv[j]
        if tot > ans:
            ans = tot
    return ans


def mitm(items, W):
    if len(items) <= 20:
        return mitm_small(items, W)
    return mitm_packed(items, W)


def sort_by_efficiency(items):
    # float-ratio sort, then an exact adjacent-order check by cross
    # multiplication (C-level map chain) so the LP bound below is never
    # invalidated by float rounding on near-tie ratios; bubble-fix only
    # when the check finds an inversion
    it = sorted(items, key=lambda x: x[1] / x[0], reverse=True)
    ws = [x[0] for x in it]
    vs = [x[1] for x in it]
    if len(ws) > 1 and not all(map(ge, map(mul, vs, ws[1:]), map(mul, vs[1:], ws))):
        n = len(ws)
        for _ in range(n):
            swapped = False
            for i in range(n - 1):
                if vs[i] * ws[i + 1] < vs[i + 1] * ws[i]:
                    ws[i], ws[i + 1] = ws[i + 1], ws[i]
                    vs[i], vs[i + 1] = vs[i + 1], vs[i]
                    swapped = True
            if not swapped:
                break
    return ws, vs


def improve_incumbent(ws, vs, W, inc, cw, cv, max_passes):
    # steepest 1-1 swap improvement + refill; ws/vs in efficiency order
    n = len(ws)
    for _ in range(max_passes):
        rem = W - cw
        inc_idx = [i for i in range(n) if inc[i]]
        inc_idx.sort(key=lambda i: ws[i])
        iw = [ws[i] for i in inc_idx]
        suf_v = [0] * len(inc_idx)
        suf_p = [0] * len(inc_idx)
        mv = None
        mp = -1
        for p in range(len(inc_idx) - 1, -1, -1):
            v = vs[inc_idx[p]]
            if mv is None or v < mv:
                mv = v
                mp = p
            suf_v[p] = mv
            suf_p[p] = mp
        best_gain = 0
        best_e = -1
        best_i = -1
        for e in range(n):
            if inc[e]:
                continue
            need = ws[e] - rem
            if need <= 0:
                if vs[e] > best_gain:
                    best_gain = vs[e]
                    best_e = e
                    best_i = -2
                continue
            p = bisect_left(iw, need)
            if p < len(inc_idx):
                gain = vs[e] - suf_v[p]
                if gain > best_gain:
                    best_gain = gain
                    best_e = e
                    best_i = inc_idx[suf_p[p]]
        if best_e < 0:
            break
        if best_i >= 0:
            inc[best_i] = False
            cw -= ws[best_i]
            cv -= vs[best_i]
        inc[best_e] = True
        cw += ws[best_e]
        cv += vs[best_e]
        for i in range(n):
            if not inc[i] and cw + ws[i] <= W:
                inc[i] = True
                cw += ws[i]
                cv += vs[i]
    return cv


def bnb(items, W, node_cap):
    ws, vs = sort_by_efficiency(items)
    n = len(ws)
    pw = [0] + list(accumulate(ws))
    pv = [0] + list(accumulate(vs))
    inc = [False] * n
    cw = 0
    cv = 0
    for i in range(n):
        if cw + ws[i] <= W:
            inc[i] = True
            cw += ws[i]
            cv += vs[i]
    best = improve_incumbent(ws, vs, W, inc, cw, cv, 20 if n <= 300 else 5)
    br = bisect_right
    nodes = 0
    stack = [(0, 0, 0)]
    while stack:
        i, cw, cv = stack.pop()
        nodes += 1
        if nodes > node_cap:
            return None
        if i == n:
            if cv > best:
                best = cv
            continue
        lo = br(pw, pw[i] + (W - cw), i, n + 1) - 1
        bnd = cv + (pv[lo] - pv[i])
        if lo < n:
            bnd += vs[lo] * (W - cw - (pw[lo] - pw[i])) // ws[lo]
        if bnd <= best:
            continue
        stack.append((i + 1, cw, cv))
        if cw + ws[i] <= W:
            stack.append((i + 1, cw + ws[i], cv + vs[i]))
    return best


def pareto(items, W, iter_budget):
    # Pareto frontier of (weight, value) pairs merged item by item;
    # returns None when the merge work passes iter_budget
    ws = [0]
    vs = [0]
    br = bisect_right
    iters = 0
    for wt, val in items:
        k = br(ws, W - wt)
        sw = list(map(add, ws[:k], repeat(wt)))
        sv = list(map(add, vs[:k], repeat(val)))
        nws = []
        nvs = []
        aw = nws.append
        av = nvs.append
        i = 0
        j = 0
        n = len(ws)
        bestv = -1
        while i < n and j < k:
            wi = ws[i]
            wj = sw[j]
            if wi < wj:
                v = vs[i]
                i += 1
                w = wi
            elif wj < wi:
                v = sv[j]
                j += 1
                w = wj
            else:
                v = vs[i]
                svj = sv[j]
                if svj > v:
                    v = svj
                i += 1
                j += 1
                w = wi
            if v > bestv:
                bestv = v
                aw(w)
                av(v)
        while i < n:
            v = vs[i]
            if v > bestv:
                bestv = v
                aw(ws[i])
                av(v)
            i += 1
        while j < k:
            v = sv[j]
            if v > bestv:
                bestv = v
                aw(sw[j])
                av(v)
            j += 1
        ws = nws
        vs = nvs
        iters += n + k
        if iters > iter_budget:
            return None
    return vs[-1]


def dp_cap(items, W):
    dp = [0] * (W + 1)
    if W >= 300:
        zp = zip
        for wt, val in items:
            dp[wt:] = [a if a >= b + val else b + val for a, b in zp(dp[wt:], dp)]
    else:
        for wt, val in items:
            for c in range(W, wt - 1, -1):
                nv = dp[c - wt] + val
                if nv > dp[c]:
                    dp[c] = nv
    return dp[W]


def dp_val(items, W, sv):
    INF = 10 ** 18
    dp = [INF] * (sv + 1)
    dp[0] = 0
    if sv >= 200:
        zp = zip
        for wt, val in items:
            dp[val:] = [a if a <= b + wt else b + wt for a, b in zp(dp[val:], dp)]
    else:
        for wt, val in items:
            for c in range(sv, val - 1, -1):
                nv = dp[c - val] + wt
                if nv < dp[c]:
                    dp[c] = nv
    for v in range(sv, -1, -1):
        if dp[v] <= W:
            return v
    return 0


def grouped_trim_dp(groups, W):
    # per weight keep only the top W//w values (no solution uses more),
    # then plain capacity DP over the survivors
    from heapq import nlargest
    dp = [0] * (W + 1)
    zp = zip
    for w, vals in groups:
        k = W // w
        if len(vals) > k:
            vals = nlargest(k, vals)
        for val in vals:
            dp[w:] = [a if a >= b + val else b + val for a, b in zp(dp[w:], dp)]
    return dp[W]


def grouped_dc(groups, W):
    # bounded knapsack per weight group; prefix values are concave
    # (sorted descending), so each residue class is a monotone
    # divide-and-conquer max-plus convolution
    dp = [0] * (W + 1)
    for w, vals in groups:
        vals.sort(reverse=True)
        k = W // w
        if len(vals) > k:
            vals = vals[:k]
        pref = [0] + list(accumulate(vals))
        cnt = len(vals)
        ndp = dp[:]
        for r in range(w):
            if r > W:
                break
            dpr = dp[r::w]
            maxj = len(dpr) - 1
            ndpr = dpr[:]
            stack = [(0, maxj, 0, maxj)]
            while stack:
                jlo, jhi, ilo, ihi = stack.pop()
                if jlo > jhi:
                    continue
                mid = (jlo + jhi) // 2
                lo = ilo if ilo > mid - cnt else mid - cnt
                if lo < 0:
                    lo = 0
                hi = ihi if ihi < mid else mid
                if hi - lo > 24:
                    seg = list(map(add, dpr[lo:hi + 1], pref[mid - hi:mid - lo + 1][::-1]))
                    bestv = max(seg)
                    besti = lo + seg.index(bestv)
                else:
                    besti = lo
                    bestv = -1
                    for i in range(lo, hi + 1):
                        val = dpr[i] + pref[mid - i]
                        if val > bestv:
                            bestv = val
                            besti = i
                ndpr[mid] = bestv
                stack.append((mid + 1, jhi, besti, ihi))
                stack.append((jlo, mid - 1, ilo, besti))
            ndp[r::w] = ndpr
        dp = ndp
    return dp[W]


def solve_core(core, Wc):
    cn = len(core)
    csv = sum(map(GET1, core))
    cap_cells = cn * (Wc + 1) if Wc <= 4000000 else None
    val_cells = cn * (csv + 1) if csv <= 4000000 else None
    dense_cells = None
    if cap_cells is not None or val_cells is not None:
        dense_cells = min(x for x in (cap_cells, val_cells) if x is not None)
    if cn <= 32:
        mitm_est = 1 << ((cn + 1) // 2)
        if dense_cells is None or mitm_est * 3 < dense_cells:
            return mitm(core, Wc)
    if dense_cells is None:
        ans = bnb(core, Wc, 200000)
        if ans is not None:
            return ans
        return pareto(core, Wc, 10 ** 18)
    if cn <= 55 and dense_cells > 200000 and not (cn > 45 and dense_cells <= 800000):
        ans = bnb(core, Wc, 6000)
        if ans is not None:
            return ans
    if dense_cells > 80000:
        ans = pareto(core, Wc, int(dense_cells * 0.2))
        if ans is not None:
            return ans
    if val_cells is not None and (cap_cells is None or val_cells < cap_cells):
        return dp_val(core, Wc, csv)
    return dp_cap(core, Wc)


def solve_case(items, W):
    # items: usable only (weight <= W, value > 0), not all fitting
    n = len(items)
    if n <= 20:
        return mitm_small(items, W)
    # core reduction around the LP break item
    ws, vs = sort_by_efficiency(items)
    pw = [0] + list(accumulate(ws))
    pv = [0] + list(accumulate(vs))
    inc = [False] * n
    cw = 0
    cv = 0
    for i in range(n):
        if cw + ws[i] <= W:
            inc[i] = True
            cw += ws[i]
            cv += vs[i]
    if n <= 2000:
        best = improve_incumbent(ws, vs, W, inc, cw, cv, 20 if n <= 300 else 5)
    else:
        best = cv
    b = bisect_right(pw, W) - 1
    rem = W - pw[b]
    lp_floor = pv[b] + vs[b] * rem // ws[b]
    if lp_floor <= best:
        return best
    wb = ws[b]
    vb = vs[b]
    thresh = (pv[b] - best) * wb + vb * rem
    core = []
    fixed_w = 0
    fixed_v = 0
    for i in range(n):
        if i == b:
            core.append((ws[i], vs[i]))
            continue
        rc = vs[i] * wb - vb * ws[i]
        if rc < 0:
            rc = -rc
        if rc >= thresh:
            if i < b:
                fixed_w += ws[i]
                fixed_v += vs[i]
        else:
            core.append((ws[i], vs[i]))
    Wc = W - fixed_w
    if not core:
        return best if best >= fixed_v else fixed_v
    cand = fixed_v + solve_core(core, Wc)
    return best if best >= cand else cand


def solve_ws(ws, vs, W):
    if W == 0 or not ws:
        return 0
    N = len(ws)
    # all-fit shortcut with C-level sums; only worth its pass when W is
    # huge (the cases built that way), smaller W goes through items below
    if W > 10 ** 12 and sum(ws) <= W:
        return sum(vs)
    # grouped bounded path straight from the slices: few distinct usable
    # weights, many items each (sample gates keep the grouping pass from
    # being wasted on cases it cannot serve)
    if W <= 4000 and N >= 400:
        sn = 2000 if N > 2000 else N
        usable_sample_w = [w for w, v in zip(ws[:sn], vs[:sn]) if w <= W and v > 0]
        if len(usable_sample_w) * N // sn >= 400 and len(set(usable_sample_w)) <= 64:
            by_w = [[] for _ in range(W + 1)]
            n = 0
            for w, v in zip(ws, vs):
                if w <= W and v > 0:
                    by_w[w].append(v)
                    n += 1
            groups = [(w, by_w[w]) for w in range(1, W + 1) if by_w[w]]
            distinct = len(groups)
            if distinct <= 64 and n >= 20 * distinct:
                cells = 0
                for w, vals in groups:
                    k = W // w
                    cells += (len(vals) if len(vals) < k else k) * W
                if cells <= 300000:
                    return grouped_trim_dp(groups, W)
                return grouped_dc(groups, W)
    items = [(w, v) for w, v in zip(ws, vs) if w <= W and v > 0]
    if not items:
        return 0
    if len(items) <= 20:
        return mitm_small(items, W)
    if sum(map(GET0, items)) <= W:
        return sum(map(GET1, items))
    return solve_case(items, W)


def main():
    if len(sys.argv) >= 3:
        inp = sys.argv[1]
        outp = sys.argv[2]
    else:
        name = os.listdir('/input')[0]
        inp = '/input/' + name
        base = name[:-3] if name.endswith('.in') else name
        outp = '/output/' + base + '.out'
    with open(inp, 'rb') as f:
        data = f.read()
    ints = list(map(int, data.split()))
    if not ints:
        open(outp, 'w').close()
        return
    T = ints[0]
    i = 1
    answers = []
    ap = answers.append
    sws = solve_ws
    for _ in range(T):
        N = ints[i]
        W = ints[i + 1]
        i += 2
        if N == 0:
            ap(0)
            continue
        ws = ints[i:i + 2 * N:2]
        vs = ints[i + 1:i + 2 * N:2]
        i += 2 * N
        ap(sws(ws, vs, W))
    with open(outp, 'w') as f:
        f.write('\n'.join(map(str, answers)))
        if answers:
            f.write('\n')


if __name__ == '__main__':
    main()
