import sys, gc
gc.disable()
MASK = (1 << 48) - 1
SENT = -10 ** 18

_T1 = '''
def _trim(ws, vs, W):
    n = len(ws)
    if W <= 512:
        slots = [[] for _ in range(W + 1)]
        for w, v in zip(ws, vs): slots[w].append(v)
        kept = 0
        for w in range(1, W + 1):
            c = len(slots[w])
            if c:
                k = W // w
                kept += c if c < k else k
        if kept > n * 3 // 5: return ws, vs
        nws = []; nvs = []
        for w in range(1, W + 1):
            g = slots[w]
            if not g: continue
            k = W // w
            if len(g) > k: g = sorted(g, reverse=True)[:k]
            nvs += g; nws += [w] * len(g)
        return nws, nvs
    cnt = {}
    for w in ws: cnt[w] = cnt.get(w, 0) + 1
    kept = 0
    for w, c in cnt.items():
        k = W // w
        kept += c if c < k else k
    if kept > n * 3 // 5: return ws, vs
    groups = {}
    for w, v in zip(ws, vs):
        g = groups.get(w)
        if g is None: groups[w] = [v]
        else: g.append(v)
    nws = []; nvs = []
    for w, g in groups.items():
        k = W // w
        if len(g) > k: g = sorted(g, reverse=True)[:k]
        nvs += g; nws += [w] * len(g)
    return nws, nvs

'''

_TG = '''
def _bounded(dp, step, pref, dim, maximize):
    cnt = len(pref) - 1
    ndp = dp[:]
    for r in range(step):
        top = (dim - r) // step
        if top < 0: continue
        vals = [dp[r + j * step] for j in range(top + 1)]
        stack = [(0, top, 0, top)]
        while stack:
            mlo, mhi, jlo, jhi = stack.pop()
            if mlo > mhi: continue
            m = (mlo + mhi) // 2
            jmin = m - cnt
            if jmin < jlo: jmin = jlo
            jmax = m if m < jhi else jhi
            bestj = jmin
            if maximize:
                best = vals[jmin] + pref[m - jmin]
                for j in range(jmin + 1, jmax + 1):
                    val = vals[j] + pref[m - j]
                    if val > best: best = val; bestj = j
            else:
                best = vals[jmin] + pref[m - jmin]
                for j in range(jmin + 1, jmax + 1):
                    val = vals[j] + pref[m - j]
                    if val < best: best = val; bestj = j
            ndp[r + m * step] = best
            stack.append((mlo, m - 1, jlo, bestj))
            stack.append((m + 1, mhi, bestj, jhi))
    return ndp

def _dp_grouped(ws, vs, W, sv):
    if W <= sv:
        groups = {}
        for w, v in zip(ws, vs):
            g = groups.get(w)
            if g is None: groups[w] = [v]
            else: g.append(v)
        dp = [0] * (W + 1)
        for w, g in groups.items():
            g.sort(reverse=True)
            pref = [0]; s = 0
            for v in g: s += v; pref.append(s)
            dp = _bounded(dp, w, pref, W, True)
        return dp[W]
    groups = {}
    for w, v in zip(ws, vs):
        g = groups.get(v)
        if g is None: groups[v] = [w]
        else: g.append(w)
    dp = [0] + [10 ** 30] * sv
    for v, g in groups.items():
        g.sort()
        pref = [0]; s = 0
        for w in g: s += w; pref.append(s)
        dp = _bounded(dp, v, pref, sv, False)
    for x in range(sv, -1, -1):
        if dp[x] <= W: return x
    return 0
'''

_T1B = '''
def _dp(ws, vs, W):
    sv = sum(vs)
    n = len(ws)
    if n >= 150 and ((W if W < sv else sv) >= 400 or n >= 5000):
        if W <= sv:
            if len(set(ws)) * 8 <= n: _install_g(); return _dp_grouped(ws, vs, W, sv)
        elif len(set(vs)) * 8 <= n:
            _install_g(); return _dp_grouped(ws, vs, W, sv)
    if W <= sv:
        dp = [0] * (W + 1)
        for w, v in zip(ws, vs):
            dp[w:] = [a if a >= b + v else b + v for a, b in zip(dp[w:], dp)]
        return dp[W]
    dp = [0] + [SENT] * sv
    for w, v in zip(ws, vs):
        dp[v:] = [a if a >= b - w else b - w for a, b in zip(dp[v:], dp)]
    for x in range(sv, -1, -1):
        if dp[x] >= -W: return x
    return 0

def _enum(part, W, budget):
    keys = [0]; work = 0; strikes = 0
    for w, v in part:
        add = (w << 48) | v
        lim = (W - w + 1) << 48
        new = [k + add for k in keys if k < lim]
        keys = sorted(keys + new)
        work += len(keys)
        if budget is not None and work > budget: return None
        if strikes < 2:
            out = []; bestv = -1; lw = -1; ap = out.append; MK = MASK
            for k in keys:
                kw = k >> 48; kv = k & MK
                if kw == lw: out[-1] = k; bestv = kv
                elif kv > bestv: ap(k); bestv = kv; lw = kw
            if len(out) > len(keys) * 9 // 10 and len(keys) >= 512: strikes += 1
            keys = out
    return keys

def _mitm(ws, vs, W, budget=None):
    order = sorted(range(len(ws)), key=lambda i: -ws[i])
    A = [(ws[i], vs[i]) for i in order[0::2]]
    B = [(ws[i], vs[i]) for i in order[1::2]]
    ka = _enum(A, W, budget)
    if ka is None: return None
    kb = _enum(B, W, budget)
    if kb is None: return None
    bw = [k >> 48 for k in kb]
    bv = []; bestv = -1
    for k in kb:
        kv = k & MASK
        if kv > bestv: bestv = kv
        bv.append(bestv)
    best = 0; j = len(kb) - 1
    for k in ka:
        wa = k >> 48
        while j >= 0 and bw[j] + wa > W: j -= 1
        if j < 0: break
        cand = (k & MASK) + bv[j]
        if cand > best: best = cand
    return best

def _subset(ws, W):
    bits = 1
    for w in ws: bits |= bits << w
    return (bits & ((1 << (W + 1)) - 1)).bit_length() - 1

def _solve_small(ws, vs, W):
    n = len(ws)
    if n <= 30: return _mitm(ws, vs, W)
    return _dp(ws, vs, W)

def _solve_core(ws, vs, W):
    n = len(ws)
    if n == 0: return 0
    sw = sum(ws); sv = sum(vs)
    if sw <= W: return sv
    if n == 1: return vs[0]
    dim = W if W < sv else sv
    cells = n * dim
    if n <= 44:
        est = (1 << (n // 2)) * 240
        if est < cells * 48: return _mitm(ws, vs, W)
    if cells > 60000 and n <= 80:
        r = _mitm(ws, vs, W, budget=max(8192, cells // 3))
        if r is not None: return r
    if dim <= 4000000: return _dp(ws, vs, W)
    return _mitm(ws, vs, W)
'''

_T2 = '''
from itertools import accumulate as _acc

def _order(ws, vs):
    ratios = [-v / w for w, v in zip(ws, vs)]
    idx = sorted(range(len(ws)), key=ratios.__getitem__)
    ws = [ws[i] for i in idx]; vs = [vs[i] for i in idx]
    for i in range(1, len(ws)):
        j = i
        while j > 0 and vs[j] * ws[j - 1] > vs[j - 1] * ws[j]:
            ws[j], ws[j - 1] = ws[j - 1], ws[j]
            vs[j], vs[j - 1] = vs[j - 1], vs[j]
            j -= 1
    return ws, vs

def _prefix(ws, vs):
    return [0] + list(_acc(ws)), [0] + list(_acc(vs))

def _greedy(ws, vs, W, pw, pv, b):
    z = pv[b]; room = W - pw[b]
    taken = [True] * b + [False] * (len(ws) - b)
    for i in range(b + 1, len(ws)):
        if ws[i] <= room: room -= ws[i]; z += vs[i]; taken[i] = True
    if ws[b] <= W:
        val = vs[b]; room = W - ws[b]
        tk = [False] * len(ws); tk[b] = True
        for i in range(len(ws)):
            if i != b and ws[i] <= room: room -= ws[i]; val += vs[i]; tk[i] = True
        if val > z: z = val; taken = tk
    return z, taken

def _improve(ws, vs, W, z, taken, b):
    n = len(ws)
    lo = b - 48 if b > 48 else 0
    hi = b + 48 if b + 48 < n else n
    room = W - sum(ws[i] for i in range(n) if taken[i])
    for _ in range(2):
        moved = False
        for j in range(lo, hi):
            if taken[j]: continue
            if ws[j] <= room:
                taken[j] = True; room -= ws[j]; z += vs[j]; moved = True; continue
            for i in range(lo, hi):
                if taken[i] and ws[j] - ws[i] <= room and (vs[j] > vs[i] or (vs[j] == vs[i] and ws[j] < ws[i])):
                    taken[i] = False; taken[j] = True
                    room += ws[i] - ws[j]; z += vs[j] - vs[i]; moved = True
                    break
        if not moved: break
    return z, taken

def _drop_refill(ws, vs, W, z, taken, b):
    n = len(ws)
    lo = b - 32 if b > 32 else 0
    hi = b + 32 if b + 32 < n else n
    base_w = sum(ws[i] for i in range(n) if taken[i])
    best = z; best_tk = taken
    rlo = b - 160 if b > 160 else 0
    rhi = b + 160 if b + 160 < n else n
    for i in range(lo, hi):
        if not taken[i]: continue
        room = W - base_w + ws[i]; val = z - vs[i]
        tk = taken[:]; tk[i] = False
        for j in range(rlo, rhi):
            if not tk[j] and ws[j] <= room: tk[j] = True; room -= ws[j]; val += vs[j]
        if val > best: best = val; best_tk = tk
    return best, best_tk

def _core_solve(ws, vs, W):
    ws, vs = _order(ws, vs)
    n0 = len(ws)
    fw = 0; fv = 0; ztot = 0; proven = False
    cw = ws; cv = vs
    for _ in range(6):
        if not cw: break
        if fw:
            Wc0 = W - fw
            pairs = [(w, v) for w, v in zip(cw, cv) if w <= Wc0]
            if len(pairs) < len(cw):
                cw = [w for w, v in pairs]; cv = [v for w, v in pairs]
                if not cw: break
        pw, pv = _prefix(cw, cv)
        if pw[-1] <= W - fw:
            fv += pv[-1]; cw = []; cv = []; break
        Wc = W - fw
        b = 0
        while pw[b + 1] <= Wc: b += 1
        rem = Wc - pw[b]
        ubx = pv[b] * cw[b] + rem * cv[b]
        zc, taken = _greedy(cw, cv, Wc, pw, pv, b)
        if _ >= 1 and len(cw) > 40:
            zc, taken = _improve(cw, cv, Wc, zc, taken, b)
            zc, taken = _drop_refill(cw, cv, Wc, zc, taken, b)
        if fv + zc > ztot: ztot = fv + zc
        if ubx < (ztot - fv + 1) * cw[b]: proven = True; break
        if _ == 1 and 56 < n0 <= 3000 and len(cw) > 24 and len(cw) * (Wc if Wc < pv[-1] else pv[-1]) > 30000:
            s = b - 12 if b > 12 else 0
            e = s + 24
            if e > len(cw): e = len(cw); s = e - 24
            cand = fv + pv[s] + _mitm(cw[s:e], cv[s:e], Wc - pw[s])
            if cand > ztot: ztot = cand
            if ubx < (ztot - fv + 1) * cw[b]: proven = True; break
        need = ztot - fv
        wb = cw[b]; vb = cv[b]; lim = (need + 1) * wb
        ncw = []; ncv = []; shrank = False
        for i in range(len(cw)):
            w = cw[i]; v = cv[i]
            if i < b:
                if ubx - (v * wb - w * vb) < lim:
                    fw += w; fv += v; shrank = True; continue
            elif i > b:
                if ubx - (w * vb - v * wb) < lim:
                    shrank = True; continue
            ncw.append(w); ncv.append(v)
        prev = len(cw); cw = ncw; cv = ncv
        if not shrank: break
        if prev - len(cw) < prev // 20: break
    if not cw: return fv if fv > ztot else ztot
    if proven: return ztot
    Wc = W - fw
    opt = fv + _solve_core(cw, cv, Wc)
    return opt if opt > ztot else ztot
'''

_installed = [0, 0, 0]

def _install(tier):
    if tier == 1 and not _installed[0]:
        exec(_T1, globals()); exec(_T1B, globals()); _installed[0] = 1
    if tier == 2 and not _installed[1]:
        _install(1); exec(_T2, globals()); _installed[1] = 1

def _install_g():
    if not _installed[2]:
        exec(_TG, globals()); _installed[2] = 1

def _tiny(ws, vs, W):
    d = {0: 0}
    for w, v in zip(ws, vs):
        nd = dict(d)
        for sw, sv in d.items():
            nw = sw + w
            if nw <= W and sv + v > nd.get(nw, -1): nd[nw] = sv + v
        d = nd
    return max(d.values())

def _case(ws, vs, W):
    n = len(ws)
    if n <= 13 and W <= 96: return _tiny(ws, vs, W)
    if sum(ws) <= W: return sum(vs)
    base = 0; uws = []; uvs = []
    aw = uws.append; av = uvs.append
    for w, v in zip(ws, vs):
        if w == 0: base += v
        elif w <= W and v > 0: aw(w); av(v)
    n = len(uws)
    if n == 0: return base
    if sum(uws) <= W: return base + sum(uvs)
    if W <= 2000000 and all(w == v for w, v in zip(uws, uvs)):
        _install(1); return base + _subset(uws, W)
    sv = sum(uvs)
    dim = W if W < sv else sv
    cells = n * dim
    if n >= 1000:
        _install(1); uws, uvs = _trim(uws, uvs, W); n = len(uws)
        if n == 0: return base
        if sum(uws) <= W: return base + sum(uvs)
        sv = sum(uvs); dim = W if W < sv else sv; cells = n * dim
        if dim <= 600 and cells <= 2000000 and n >= 150:
            distinct = len(set(uws)) if W <= sv else len(set(uvs))
            if distinct * 4 <= n:
                return base + _dp(uws, uvs, W)
    if n <= 30:
        _install(1); return base + _mitm(uws, uvs, W)
    if cells <= 8000:
        _install(1); return base + _dp(uws, uvs, W)
    _install(2)
    return base + _core_solve(uws, uvs, W)

def main():
    argv = sys.argv
    if len(argv) > 2:
        inp = argv[1]; outp = argv[2]
    else:
        import os
        name = os.listdir("/input")[0]
        inp = "/input/" + name
        outp = "/output/" + name.rsplit(".", 1)[0] + ".out"
    nums = list(map(int, open(inp, "rb").read().split()))
    if not nums:
        open(outp, "w").write(""); return
    t = nums[0]; i = 1; ans = []; ap = ans.append
    for _ in range(t):
        n = nums[i]; W = nums[i + 1]; i += 2
        j = i + 2 * n
        ap(str(_case(nums[i:j:2], nums[i + 1:j:2], W)))
        i = j
    open(outp, "w").write("\n".join(ans) + "\n")

main()
