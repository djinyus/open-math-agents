"""A two-sided certificate for the three-dimensional Lieb-Oxford constant.

The finite-square interval arithmetic is adapted from chinwas, LeftToSolve PR
227413 (7a5ede72). The numerical inputs derive from Bojan Tunguz's PC-591
certificate (635ce663), building on Jing-Hong Han and Ye Li. See README for the
analytic arguments, changes, attribution, and complete reproducibility details.
"""
import json
# ---------------------------------------------------------------------------------------------
# Rigorous core: outward-rounded interval arithmetic in IEEE binary64 (every elementary operation
# is widened by one ulp with nextafter), exact rational preprocessing with fractions.Fraction.
# ---------------------------------------------------------------------------------------------
import time
import numpy as np
from fractions import Fraction as Fr

INF = float('inf')
REXP = 24          # radii   r_i  = RAD[i] / 2^REXP,  RAD[-1] = 2^REXP  (largest radius exactly 1)
MEXP = 30          # masses  p_i  = PM[i]  / 2^MEXP,  channels z_li = ZM[l][i] / 2^MEXP
XBITS = 28         # every abscissa used is a binary64 number with at most XBITS significant bits,
                   # so r_i * x is computed exactly (24 + 28 <= 53)
MIS_MARGIN = 1e-14  # checked threshold error bound; see README


def dn(a):
    return np.nextafter(a, -INF)


def up(a):
    return np.nextafter(a, INF)


def fr_to_iv(q):
    """Fraction -> (lo, hi) binary64 with lo <= q <= hi."""
    f = q.numerator / q.denominator          # correctly rounded int/int division
    F = Fr(f)
    if F == q:
        return f, f
    if F < q:
        return f, float(np.nextafter(f, INF))
    return float(np.nextafter(f, -INF)), f


def round_bits(q, bits=XBITS):
    """Round a positive Fraction to the nearest binary64 with at most `bits` significant bits (exact)."""
    q = Fr(q)
    assert q > 0
    e = q.numerator.bit_length() - q.denominator.bit_length()
    # scale so that the integer part has `bits` bits
    sh = bits - 1 - e
    m = q * (Fr(2) ** sh)
    mi = (m.numerator * 2 + m.denominator) // (2 * m.denominator)   # round half up
    val = Fr(mi) / (Fr(2) ** sh)
    f = float(val)
    assert Fr(f) == val
    return f


def mant_bits_ok(f, bits=XBITS):
    m, e = np.frexp(f)
    return float(m * 2.0 ** bits) == float(int(m * 2.0 ** bits))


# ---- interval helpers on numpy arrays; an interval is a pair (lo, hi) ----
def i_add(a, b):
    return dn(a[0] + b[0]), up(a[1] + b[1])


def i_sub(a, b):
    return dn(a[0] - b[1]), up(a[1] - b[0])


def i_mulpos(c, b):
    """c = (lo, hi) with lo >= 0, b arbitrary."""
    lo = np.where(b[0] >= 0, c[0] * b[0], c[1] * b[0])
    hi = np.where(b[1] >= 0, c[1] * b[1], c[0] * b[1])
    return dn(lo), up(hi)


def i_mul(a, b):
    p1 = a[0] * b[0]; p2 = a[0] * b[1]; p3 = a[1] * b[0]; p4 = a[1] * b[1]
    lo = np.minimum(np.minimum(p1, p2), np.minimum(p3, p4))
    hi = np.maximum(np.maximum(p1, p2), np.maximum(p3, p4))
    return dn(lo), up(hi)


def i_cube_pos(x):
    """x exact positive array -> interval of x^3."""
    s = x * x
    return dn(dn(s) * x), up(up(s) * x)


class Shells:
    """Exact data of the trial state: radii, masses p, zero-mass channels z (W = p p^T - sum_l z_l z_l^T)."""

    def __init__(self, RAD, PM, ZM):
        n = len(RAD)
        if not (all(isinstance(v, int) for v in RAD) and RAD[-1] == 2 ** REXP and RAD[0] > 0
                and all(RAD[i] < RAD[i + 1] for i in range(n - 1))):
            raise ValueError('radii must be increasing positive integers ending with 2^REXP')
        if not (len(PM) == n and all(isinstance(v, int) and v >= 0 for v in PM) and sum(PM) == 2 ** MEXP):
            raise ValueError('masses must be nonnegative integers summing to 2^MEXP')
        for z in ZM:
            if not (len(z) == n and all(isinstance(v, int) for v in z) and sum(z) == 0):
                raise ValueError('every channel must be an integer vector with zero sum')
        self.n = n
        self.RAD, self.PM, self.ZM = RAD, PM, ZM
        self.r = np.array([R / 2 ** REXP for R in RAD])
        assert all(Fr(float(self.r[i])) == Fr(RAD[i], 2 ** REXP) for i in range(n))
        # exact integer weights: W_ij = Wi[i][j] / 2^(2 MEXP)
        Wi = [[PM[i] * PM[j] - sum(z[i] * z[j] for z in ZM) for j in range(n)] for i in range(n)]
        for i in range(n):
            assert sum(Wi[i]) == PM[i] * 2 ** MEXP          # row sums of W equal p_i (exact)
        self.Wi = Wi
        sW = Fr(1, 2 ** (2 * MEXP))
        # exact prefix sums along i for each column j, converted to binary64 intervals
        def build(fun):
            lo = np.zeros((n + 1, n)); hi = np.zeros((n + 1, n))
            for j in range(n):
                acc = Fr(0)
                for i in range(n):
                    acc += fun(i, j)
                    lo[i + 1, j], hi[i + 1, j] = fr_to_iv(acc)
            return lo, hi
        R = RAD; s24 = 2 ** REXP
        self.S0 = build(lambda i, j: Fr(Wi[i][j]) * sW)
        self.S1 = build(lambda i, j: Fr(Wi[i][j] * R[i]) * sW / s24)
        self.Sm = build(lambda i, j: Fr(Wi[i][j] * s24, R[i]) * sW)
        pos = lambda v: v if v > 0 else 0
        neg = lambda v: -v if v < 0 else 0
        self.Pp_inv = build(lambda i, j: Fr(pos(Wi[i][j]) * s24, R[i]) * sW)
        self.Pp_r2 = build(lambda i, j: Fr(pos(Wi[i][j]) * R[i] * R[i]) * sW / (s24 * s24))
        self.Pn_r2 = build(lambda i, j: Fr(neg(Wi[i][j]) * R[i] * R[i]) * sW / (s24 * s24))
        self.Pn_r = build(lambda i, j: Fr(neg(Wi[i][j]) * R[i]) * sW / s24)
        self.Pn_inv = build(lambda i, j: Fr(neg(Wi[i][j]) * s24, R[i]) * sW)
        self.Pp_r = build(lambda i, j: Fr(pos(Wi[i][j]) * R[i]) * sW / s24)
        # exact scalars
        self.Pmass = sum(pos(Wi[i][j]) for i in range(n) for j in range(n)) * sW      # sum of W_+
        self.p = [Fr(v, 2 ** MEXP) for v in PM]
        self.rq = [Fr(v, 2 ** REXP) for v in RAD]
        self.D = sum(self.p[i] * self.p[j] / max(self.rq[i], self.rq[j]) for i in range(n) for j in range(n)) / 2

    # -----------------------------------------------------------------------------------------
    def K_upper(self, xv, yv, chunk=400000):
        """Rigorous upper bound of K(x,y) = sum_ij W_ij k(r_i x, r_j y) for exact arrays xv, yv > 0."""
        out = np.empty(xv.shape)
        for s in range(0, len(xv), chunk):
            out[s:s + chunk] = up(self._K_iv(xv[s:s + chunk], yv[s:s + chunk])[1] + MIS_MARGIN)
        return out

    def _K_iv(self, xv, yv):
        r = self.r; n = self.n
        S0l, S0h = self.S0; S1l, S1h = self.S1; Sml, Smh = self.Sm
        lo = np.zeros(xv.shape); hi = np.zeros(xv.shape)
        ix = 1.0 / xv
        inv_x = (dn(ix), up(ix))
        x4 = xv * 0.25
        for j in range(n):
            be = r[j] * yv                                   # exact
            t1 = np.abs(1.0 - be) / xv
            t2 = (1.0 + be) / xv
            ilo = np.searchsorted(r, t1, side='right')        # Z:  r_i x <= |1-be|
            ihi = np.maximum(np.searchsorted(r, t2, side='left'), ilo)   # M: up to r_i x < 1+be
            ib = 1.0 / be
            ibl, ibh = dn(ib), up(ib)
            # Z-term: (1 - 1/be)_+ * sum_{i<ilo} W_ij
            cz = (np.maximum(dn(1.0 - ibh), 0.0), np.maximum(up(1.0 - ibl), 0.0))
            T = i_mulpos(cz, (S0l[ilo, j], S0h[ilo, j]))
            # M-term
            mm = ihi > ilo
            if mm.any():
                c1 = x4 / be
                c1 = (dn(c1), up(c1))
                c2 = (dn(0.5 - 0.5 * ibh), up(0.5 - 0.5 * ibl))
                d = be - 1.0
                dl, dh = dn(d), up(d)
                adl = np.where(dl > 0, dl, np.where(dh < 0, -dh, 0.0))
                adh = np.maximum(np.abs(dl), np.abs(dh))
                den = be * xv
                c3 = (dn(dn(adl * adl) / (up(den) * 4.0)), up(up(adh * adh) / (dn(den) * 4.0)))
                dS1 = (np.where(mm, dn(S1l[ihi, j] - S1h[ilo, j]), 0.0), np.where(mm, up(S1h[ihi, j] - S1l[ilo, j]), 0.0))
                dS0 = (np.where(mm, dn(S0l[ihi, j] - S0h[ilo, j]), 0.0), np.where(mm, up(S0h[ihi, j] - S0l[ilo, j]), 0.0))
                dSm = (np.where(mm, dn(Sml[ihi, j] - Smh[ilo, j]), 0.0), np.where(mm, up(Smh[ihi, j] - Sml[ilo, j]), 0.0))
                M = i_add(i_add(i_mulpos(c1, dS1), i_mul(c2, dS0)), i_mulpos(c3, dSm))
                T = i_add(T, M)
            # O-term: sum_{i>=ihi} W_ij (1 - 1/(r_i x))
            oo = ihi < n
            if oo.any():
                oS0 = (np.where(oo, dn(S0l[n, j] - S0h[ihi, j]), 0.0), np.where(oo, up(S0h[n, j] - S0l[ihi, j]), 0.0))
                oSm = (np.where(oo, dn(Sml[n, j] - Smh[ihi, j]), 0.0), np.where(oo, up(Smh[n, j] - Sml[ihi, j]), 0.0))
                T = i_add(T, i_sub(oS0, i_mulpos(inv_x, oSm)))
            lo, hi = i_add((lo, hi), T)
        return lo, hi

    # -----------------------------------------------------------------------------------------
    def curv_upper(self, x0, x1, y0, y1):
        """Rigorous upper bound of sup over [x0,x1]x[y0,y1] of (-d^2K/dx^2)_+ (arrays of cells).

        For each shell j: pairs staying in the M or O regime on the whole cell are summed exactly
        (their contribution is (2 t_j - s_j g(beta)/2)/x^3, g(b) = (b-1)^2/b); regime-crossing pairs
        get pairwise bounds (W>0: 2 r^2/max(alpha0,1+beta0)^3 from O; W<0: r^2/(2 beta0) *
        min(1/tmin, 1/alpha0, tmax^2/alpha0^3) from M); stable-Z pairs contribute 0."""
        r = self.r; n = self.n
        ss = np.searchsorted
        wl, wh = 1.0 - 1e-12, 1.0 + 1e-12
        acc = np.zeros(x0.shape)
        x0c = i_cube_pos(x0); x1c = i_cube_pos(x1)
        Pl, Ph = self.Sm                      # prefix of W/r (signed)
        for j in range(n):
            b0 = r[j] * y0; b1 = r[j] * y1    # exact
            tmin = np.maximum(np.maximum(b0 - 1.0, 1.0 - b1), 0.0)
            tmax = np.maximum(np.abs(b0 - 1.0), np.abs(b1 - 1.0))
            tminl = dn(tmin) * (tmin > 0); tmaxh = up(tmax)
            B1 = tmin / x1; B2 = tmax / x0; B3 = (1.0 + b0) / x1; B4 = (1.0 + b1) / x0
            iZ = ss(r, B1 * wl, side='right')
            iO = np.maximum(ss(r, B4 * wh, side='left'), iZ)
            mlo = np.clip(ss(r, B2 * wh, side='right'), iZ, iO)
            mhi = np.clip(ss(r, B3 * wl, side='left'), mlo, iO)
            # stable sums (signed intervals)
            sM = mhi > mlo
            s = (np.where(sM, dn(Pl[mhi, j] - Ph[mlo, j]), 0.0), np.where(sM, up(Ph[mhi, j] - Pl[mlo, j]), 0.0))
            sO = iO < n
            t = (np.where(sO, dn(Pl[n, j] - Ph[iO, j]), 0.0), np.where(sO, up(Ph[n, j] - Pl[iO, j]), 0.0))
            # g(b) = (b-1)^2/b on [b0,b1]
            def g_iv(b):
                d = b - 1.0
                dl, dh = dn(d), up(d)
                adl = np.where(dl > 0, dl, np.where(dh < 0, -dh, 0.0))
                adh = np.maximum(np.abs(dl), np.abs(dh))
                return dn(dn(adl * adl) / b), up(up(adh * adh) / b)
            g0 = g_iv(b0); g1 = g_iv(b1)
            gminl = np.where((b0 <= 1.0) & (b1 >= 1.0), 0.0, np.minimum(g0[0], g1[0]))
            gmaxh = np.maximum(g0[1], g1[1])
            cands = [up(-0.5 * s[0] * gminl), up(-0.5 * s[0] * gmaxh), up(-0.5 * s[1] * gminl), up(-0.5 * s[1] * gmaxh)]
            Bm = up(2.0 * t[1] + np.maximum(np.maximum(cands[0], cands[1]), np.maximum(cands[2], cands[3])))
            Bm = np.where(sM | sO, Bm, 0.0)
            F = np.where(Bm > 0, up(Bm / x0c[0]), up(Bm / x1c[1]))
            # crossing pairs: i in [iZ, mlo) and [mhi, iO)
            iOv = ss(r, B3 * wl, side='left')
            iq = ss(r, (1.0 + b0) / x0, side='left')
            g1i = ss(r, tmin / x0, side='right')
            g2i = ss(r, tmax / x0, side='right')
            opb0 = dn(1.0 + b0)
            co1 = up(2.0 / dn(dn(opb0 * opb0) * opb0))
            co2 = up(2.0 / x0c[0])
            with np.errstate(divide='ignore', invalid='ignore', over='ignore'):
                ca = np.where(tmin > 0, up(1.0 / dn(dn(2.0 * tminl) * b0)), 0.0)
            cb = up(1.0 / dn(dn(2.0 * x0) * b0))
            cc = up(up(tmaxh * tmaxh) / dn(dn(2.0 * x0c[0]) * b0))

            def seg(P, a, b):
                b = np.maximum(a, b)
                return np.where(b > a, up(P[1][b, j] - P[0][a, j]), 0.0)

            def crossing(a, b):
                oa = np.clip(iOv, a, b); oq = np.clip(iq, oa, b)
                Op = up(up(co1 * seg(self.Pp_r2, oa, oq)) + up(co2 * seg(self.Pp_inv, oq, b)))
                m1 = np.clip(g1i, a, b); m2 = np.clip(g2i, m1, b)
                sa = seg(self.Pn_r2, a, m1)
                with np.errstate(invalid='ignore', over='ignore'):
                    ta = np.where(sa > 0, up(ca * sa), 0.0)
                Mp = up(up(ta + up(cb * seg(self.Pn_r, m1, m2))) + up(cc * seg(self.Pn_inv, m2, b)))
                return up(Op + Mp)

            X = up(crossing(iZ, mlo) + crossing(mhi, iO))
            acc = up(acc + up(F + X))
        return np.maximum(acc, 0.0)

    # -----------------------------------------------------------------------------------------
    def strip_lhs_upper(self, ya, yb, x0):
        """Upper bound on sup_{y in [ya,yb]} K0(y) + x0 E(y), with K0(y) = sum_j p_j (1-1/(r_j y))_+ and
        E(y) = sum over W_ij>0 with |1 - r_j y| < r_i x0 of W_ij r_i / (4 r_j y)."""
        r = self.r; n = self.n
        acc = np.zeros(ya.shape)
        pl = np.array([fr_to_iv(q)[1] for q in self.p])
        for j in range(n):
            bb = r[j] * yb; ba = r[j] * ya
            # K0 part, increasing in y: evaluate at yb
            k0 = np.maximum(up(1.0 - dn(1.0 / bb)), 0.0)
            acc = up(acc + up(pl[j] * k0))
            # E part: pairs with r_i > dist(1,[ba,bb]) / x0
            dist = np.maximum(np.maximum(ba - 1.0, 1.0 - bb), 0.0)
            ilo = np.searchsorted(r, dn(dn(dist) / x0) * (1 - 1e-12), side='right')
            P = self.Pp_r
            sw = np.where(ilo < n, up(P[1][n, j] - P[0][ilo, j]), 0.0)
            e = up(up(sw * x0) / dn(dn(4.0 * r[j]) * ya))
            acc = up(acc + e)
        return acc


def cell_check(Kc, Rl, xa, xb, ya, yb, uxa, uxb, uya, uyb, Ax, Ay):
    """Sufficient condition on a (sub)cell: max_corners(K_hi - R_lo) + E_K + E_R <= 0.
    Kc, Rl: (4, m) corner arrays; u?? : upper bounds of u at the cell ends; Ax, Ay: curvature bounds."""
    dx = up(xb - xa); dy = up(yb - ya)
    EK = up(up(up(dx * dx) * 0.125 * Ax) + up(up(dy * dy) * 0.125 * Ay))
    ux = np.maximum(uxa, uxb); uy = np.maximum(uya, uyb)
    ER = up(up(up(up(dy * dy) * 0.25) * up(ya + 2.0 * yb)) * ux) + up(up(up(up(dx * dx) * 0.25) * up(xa + 2.0 * xb)) * uy)
    ER = up(ER)
    worst = np.max(up(Kc - Rl), axis=0)
    return up(worst + up(EK + ER))


# ---------------------------------------------------------------------------------------------
# Certificate verification
# ---------------------------------------------------------------------------------------------
PI_UP = Fr(314159265359, 10 ** 11)          # > pi = 3.14159265358979...
YMAX = 64.0


def strip_grid(x0):
    y0 = round_bits(Fr(1) - Fr(x0) - Fr(1, 2 ** 20))
    ys = np.geomspace(y0, YMAX, 8193)
    ys = np.array([y0] + [round_bits(Fr(float(v))) for v in ys[1:-1]] + [YMAX])
    ys = np.maximum.accumulate(ys)
    ys = np.unique(ys)
    return ys


def verify(data, log=print):
    t_start = time.time()
    sh = Shells(data['RAD'], data['PM'], data['ZM'])
    X = np.array([float.fromhex(h) for h in data['X']])
    U = np.array([float.fromhex(h) for h in data['U']])
    N = len(X)
    if not (N >= 3 and len(U) == N and np.all(np.diff(X) > 0) and np.all(U >= 0)):
        raise ValueError('bad grid data')
    if not all(mant_bits_ok(v) for v in X):
        raise ValueError('grid nodes must have at most XBITS significant bits')
    x0 = X[0]
    if not x0 <= 0.25:
        raise ValueError('x0 too large')
    Xq = [Fr(v) for v in X]; Uq = [Fr(v) for v in U]
    res = {}
    # By Newton's theorem, 1-k(r_i x,r_j y) <= 1/(r_i x).
    # Symmetry gives K <= min(Pmass, 1+N/max(x,y)) over the whole quadrant.
    negative_moment = sum(Fr(max(-sh.Wi[i][j], 0), 2**(2*MEXP)) / sh.rq[i]
                          for i in range(sh.n) for j in range(sh.n))
    L = Xq[-1]
    P = min(sh.Pmass, 1 + negative_moment / L)
    tail_ok = min(Uq)*L**3 >= P and 2*Uq[-1]*L**3 >= P
    res['tail_ok'] = tail_ok
    assert 2*sh.Pmass < 400 and sh.rq[0]*Xq[0] > Fr(1,10**6)
    assert Fr(400*10**6*4,2**96) < Fr(1,10**14)
    log(f'tail majorant at the join: {float(P):.8f}, passed={tail_ok}')
    # ---- strip 0 < x <= x0:  u = U_0 ;  need K0(y) + x0 E(y) <= U_0 y^3 for all y > 0
    ys = strip_grid(x0)
    if not (Fr(ys[0]) <= 1 - Fr(x0)):
        raise ValueError('strip grid start')
    lhs = sh.strip_lhs_upper(ys[:-1], ys[1:], x0)
    rhs = dn(dn(dn(ys[:-1] * ys[:-1]) * ys[:-1]) * U[0])
    strip_slack = float(np.min(rhs - lhs))
    Einf = sum(max(sh.Wi[i][j], 0) * sh.RAD[i] for i in range(sh.n) for j in range(sh.n)) * Fr(1, 2 ** (2 * MEXP + REXP)) / (4 * (1 - Fr(x0)))
    strip_tail_ok = 1 + Fr(x0) * Einf <= Uq[0] * Fr(YMAX) ** 3
    strip_ok = bool(np.all(lhs <= rhs)) and strip_tail_ok
    res['strip_ok'] = strip_ok
    log(f'[strip] x0 = {x0}, {len(ys)-1} y-intervals, min slack {strip_slack:.3e}, y>=64 ok {strip_tail_ok} -> {strip_ok}')
    assert all(mant_bits_ok(v) for v in ys)
    # ---- main region [x0, X_N]^2, cells (k,l) with k <= l
    kk, ll = np.triu_indices(N - 1)
    # Discard rectangles already covered by simple global bounds.
    right_sum = up(X[kk+1]+X[ll+1])
    xmin3 = i_cube_pos(X)[0]
    umin = np.minimum(U[:-1], U[1:])
    lower = dn(dn(umin[kk]*xmin3[ll])+dn(umin[ll]*xmin3[kk]))
    moment_hi = fr_to_iv(negative_moment)[1]
    ceiling = np.minimum(fr_to_iv(sh.Pmass)[1], up(1+up(moment_hi/X[ll])))
    active = (right_sum >= 1) & (lower < ceiling)
    kk, ll = kk[active], ll[active]
    # Only corners of active rectangles need an expensive shell sum.
    corners = [(kk,ll), (kk+1,ll), (kk,ll+1), (kk+1,ll+1)]
    use = np.zeros((N,N),dtype=bool)
    for a,b in corners:
        use[np.minimum(a,b),np.maximum(a,b)] = True
    a_idx,b_idx = np.nonzero(use)
    Kn = np.full((N,N),np.nan)
    vals = sh.K_upper(X[a_idx], X[b_idx])
    Kn[a_idx,b_idx] = vals
    Kn[b_idx,a_idx] = vals
    log(f'{len(kk)} active rectangles; {len(vals)} certified corner sums')
    # curvature bounds A[k,l] >= sup_cell (-K_xx)_+ for all cells needed (both orientations)
    need = np.zeros((N - 1, N - 1), bool); need[kk, ll] = True; need[ll, kk] = True
    ck, cl = np.nonzero(need)
    A = np.full((N - 1, N - 1), np.nan)
    ch = 20000
    for st in range(0, len(ck), ch):
        a, b = ck[st:st + ch], cl[st:st + ch]
        A[a, b] = sh.curv_upper(X[a], X[a + 1], X[b], X[b + 1])
    log(f'[main] curvature bounds on {len(ck)} cells done ({time.time()-t_start:.1f}s)')
    X3 = i_cube_pos(X)
    def R_lo(ua, xb3, ub, xa3):
        return dn(dn(ua * xb3) + dn(ub * xa3))
    corners = [(kk, ll), (kk + 1, ll), (kk, ll + 1), (kk + 1, ll + 1)]
    Kc = np.array([Kn[a, b] for a, b in corners])
    Rl = np.array([R_lo(U[a], X3[0][b], U[b], X3[0][a]) for a, b in corners])
    val = cell_check(Kc, Rl, X[kk], X[kk + 1], X[ll], X[ll + 1], U[kk], U[kk + 1], U[ll], U[ll + 1], A[kk, ll], A[ll, kk])
    if not np.all(np.isfinite(val)): raise ValueError('nonfinite cell test')
    if not np.all(val <= 0):
        raise ArithmeticError(f'{np.count_nonzero(val > 0)} unresolved finite rectangles')
    log(f'all {len(val)} active rectangles passed the interpolation test')
    # ---- objective (exact):  int u = U_0 x0 + sum (U_k+U_k+1)(X_k+1-X_k)/2 + U_N X_N / 2
    J = Uq[0] * Xq[0] + sum((Uq[k] + Uq[k + 1]) * (Xq[k + 1] - Xq[k]) for k in range(N - 1)) / 2 + Uq[-1] * Xq[-1] / 2
    cube = 27 * PI_UP * J * sh.D ** 2               # >= C_LO^3  (C^3 <= (27/4) I D^2, I = 4 pi J)
    res['J'] = J; res['D'] = sh.D; res['cube'] = cube
    ok = tail_ok and strip_ok
    res['ok'] = ok
    return res


def upper_decimal(cube, digits=10):
    """Smallest m/10^digits with (m/10^digits)^3 >= cube."""
    sc = 10 ** digits
    m = int(float(cube) ** (1 / 3) * sc) - 5
    while Fr(m, sc) ** 3 < cube:
        m += 1
    s = str(m)
    return s[:-digits] + '.' + s[-digits:]


from collections import Counter
from math import isqrt


def pi_enclosure():
    def atan_partial(q, n):
        return sum(Fr((-1)**j, (2*j + 1) * q**(2*j + 1)) for j in range(n))

    return (16*atan_partial(5, 40) - 4*atan_partial(239, 15),
            16*atan_partial(5, 41) - 4*atan_partial(239, 14))


def cube_root_floor(value):
    lo, hi = 0, 1 << ((value.bit_length() + 2)//3)
    while hi - lo > 1:
        mid = (lo + hi)//2
        if mid**3 <= value:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 == value else lo


def taylor_interval(t, n, integrated):
    """Fixed-point Horner enclosure of the Taylor polynomial or its Gaussian integral."""
    scale = 10**105
    lo = hi = 0
    for j in range(n, -1, -1):
        den = t.denominator*(j+1)
        c = 2*j+1 if integrated else 1
        # Multiply the old interval by -t/(j+1), reversing its endpoints.
        lo, hi = (scale//c + ((-t.numerator*hi)//den),
                  -(-scale//c) - ((t.numerator*lo)//den))
    return Fr(lo, scale), Fr(hi, scale)


def bcc_lower():
    scale = 10**54
    pi_lo, pi_hi = pi_enclosure()
    # Round pi once to a short rational interval before the Horner loops.
    pi_lo = Fr((pi_lo*scale).__floor__(), scale)
    pi_hi = Fr((pi_hi*scale).__ceil__(), scale)
    m = 11
    direct, dual = Counter(), Counter()
    for i in range(-m, m+1):
        for j in range(-m, m+1):
            for k in range(-m, m+1):
                length = i*i + j*j + k*k
                if length and i % 2 == j % 2 == k % 2:
                    direct[length] += 1
                if length and (i+j+k) % 2 == 0:
                    dual[length] += 1
    total = Fr(0)
    for direct_space, mult, divisor in [(True, direct, 16), (False, dual, 4)]:
        a = cube_root_floor(scale**3//divisor)
        for length, count in mult.items():
            s_lo, s_hi = Fr(length*a, scale), Fr(length*(a+1), scale)
            if pi_lo*s_lo >= 80:
                summand = Fr(3, 8)**80
            elif direct_space:
                root_lo = isqrt(s_lo.numerator*scale**2//s_lo.denominator)
                integral_lo, _ = taylor_interval(pi_hi*s_hi, 319, True)
                summand = Fr(scale, root_lo) - 2*integral_lo
            else:
                _, ex_hi = taylor_interval(pi_lo*s_lo, 320, False)
                summand = ex_hi/(pi_lo*s_lo)
            assert summand >= 0
            # Upward rounding keeps the sum independent of the rational denominators.
            total += count * Fr((summand*scale).__ceil__(), scale)
    shell = m+1
    remainder = Fr(2*(24*shell**2+2), 2**(shell**2))
    return Fr(3,2) - total/2 - remainder

RAD = [
    55309, 102748, 160506, 191890, 223763, 248715, 272767, 288395, 303155, 335913, 368704, 438630, 505980,
    548726, 591250, 631752, 677595, 730027, 783140, 834292, 885524, 948291, 1015515, 1085015, 1132801,
    1177601, 1221074, 1267454, 1319318, 1377045, 1450494, 1550003, 1609436, 1661853, 1745811, 1836644,
    1912401, 1989043, 2075609, 2159821, 2265666, 2330488, 2400003, 2500791, 2604408, 2687608, 2755543,
    2851259, 2906393, 2958052, 3046514, 3105758, 3148029, 3201205, 3262360, 3326487, 3405784, 3479202,
    3604310, 3725057, 3842501, 3980330, 4138087, 4305530, 4479152, 4668307, 4876806, 5062516, 5197122,
    5339897, 5532293, 5796969, 6194559, 6471798, 6730880, 7021503, 7363248, 7711108, 8032594, 8368017,
    8724063, 9108095, 9515705, 9951616, 10454578, 10959499, 11487792, 11919626, 12364372, 12955590, 13388705,
    13723859, 14071830, 14533516, 15171462, 15592946, 16173687, 16777216
]

PM = [
    3221, 10737, 19327, 21475, 25770, 27917, 26844, 21475, 39728, 67646, 132070, 243739, 256624, 228707,
    267362, 311385, 409096, 531502, 592706, 639950, 830002, 1074816, 1316408, 1304596, 1084479, 1154273,
    1226213, 1482837, 1786706, 2369748, 3554085, 3587371, 2757369, 3738769, 5184026, 5564130, 5624260,
    6280316, 7480759, 9549860, 9204115, 7336878, 11059541, 14583561, 14447196, 13156559, 15277199, 14969035,
    12337294, 17955111, 27764816, 24336358, 19815905, 23228257, 25802016, 27575838, 28528247, 37247030,
    46498390, 43943958, 43963285, 51886426, 56821344, 58565100, 62114891, 67995775, 67733782, 56061134,
    45024142, 57236882, 443455, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0
]

ZM = [
    [2768106, 27760521, 2479571593, 20868172, 341249110, 100444253, 1672324974, 14321568, 1827110226, 34126736, 296657686, -94656784, -1353835969, -65313568, -740050782, -43068858, -848121823, -115573275, -474322230, -16325171, -550804860, -100847980, -298331650, -235154828, -6837588, -192154689, -14957224, -140712792, 9258876, -109712792, -128124243, -54222888, -22825604, -105922483, -66262755, -97322885, -91072634, -80039937, -92238718, -102332965, -79739289, -42771432, -58531814, -59764470, -46661598, -23186381, -41310069, -51300163, -11087458, -56178172, -51067161, -14816563, -21097953, -4325032, -11067057, 6343667, -4920959, 1999307, -7139309, -8305393, -21519934, -16870632, -18953691, -22644141, -20480552, -18008798, -17816598, -5417028, -4515084, -4673998, -1309965, 1140314, 5981816, 2220498, 4307852, 4604205, 6030134, 5267777, 6060199, 7122130, 7854421, 7918846, 6368363, 6148246, 4672924, 6318971, 6063420, 2977486, 3128884, 7533373, 7291781, 8938901, 7425998, 4447439, 8414915, 4257386, 2167885, 7159710],
    [2297807, 38321846, -13465796, 7502234, 149107306, -10858751, 18854906, 4258460, -43339441, -4449586, 37137508, -36937792, 26022133, -60655676, -36982890, -47144782, -29470992, -23138063, -51233591, -10463614, -15849503, 16095390, 21519934, 31646393, 35086662, 49940806, 46488726, 51907901, 51750061, 28111635, 22062173, -34233037, 14595373, -58756226, -14714558, -67209796, -132959303, -208776213, -278207580, -244770186, -223690487, -136324409, -261448618, -100796440, -66259534, 246091962, 345710508, 902364039, 180105159, 863804896, 713639955, 124266289, -103646151, -183706489, -239705346, -466804963, -160579164, -363783730, -169576046, -39713415, -14411763, 27200028, -72924250, -10602127, -23161685, -47140487, 2072322, 12461848, -35108136, 43803298, -15660525, -4425964, -22131966, -13801877, 2381559, -4817880, 14624364, 10987600, -10371272, 22072911, 14027363, 41611791, 27644557, 6139656, 6207301, -12336220, -24807731, -15877420, -1166084, -4522601, 20236812, 14248554, 14909979, 4523674, -30971009, -24556476, -9163313, 23767275],
    [19283329, -5162551, -1699733, -6775311, -21602612, -9731322, 23092965, 5942087, 1218697, 7023345, -52350283, 9955734, -61139933, 13295071, -5783173, 3032247, -9746355, 809601, 42658689, 1956358, 67400922, 1791001, 69383049, 50906100, 731218, 25111600, -8160438, -31918049, -15982647, -90200756, -107239965, -148354613, 19994147, -130468222, -137707389, -152865402, -159726612, -71324374, -38606387, 165107133, 165091027, -14639396, 464929136, 381785012, 682877252, 373229437, 516673828, 436982858, -65837554, -196562400, -558080534, -686983240, -329026707, -472713764, -193656854, -215950956, -9213779, 55421184, 134081363, 185699354, -50301583, 36614596, 33011119, -17461190, 56038586, 32039382, 21755083, 90314572, -85128399, 72603201, -23718957, 3229815, -16079284, -9914932, -29622389, -33759517, -46628312, -15109695, -7081327, 741956, -9912785, -12893492, -1178969, -419833, 9938554, 28392955, 29429116, 3460670, 6140730, -9727027, 96637, 14160507, 11828340, 44665512, 11370926, -6558415, -52129092, 5540508],
    [63198296, 56595858, 4107062, 27275190, -83125871, 8473970, -73024108, -1362578, -72617160, -4078071, -105394202, -10010495, -123913028, 1786706, -112219979, 7370164, -128957467, 13959, -77423228, -13800804, 8982924, -28759101, 149155624, 239111567, -22877143, 298644108, -31008590, 286001872, -41627897, 215292752, 112197431, 21671331, -17158394, -124406949, -224461433, -269655227, -296861697, -286697657, -258173705, -224594577, -77482284, -10522670, 44527000, 194196946, 106108241, 159684737, 39326868, -37165426, -118300579, -38919920, 67856188, 241499569, -108479063, 319825813, 18703509, 410922070, 2855080, 232088222, 43895640, -51067161, -172110077, -36876589, -45849850, -34009699, -24216099, 32899450, -66713727, 97412006, -176631604, 114527450, -31808528, 33094871, 33706903, 23702851, 22138409, -982474, -12535936, 37797860, -2105608, 52977348, -22753663, -30867930, -21220360, -7337952, -914828, -5667209, 21773337, 5814312, -57134876, -36943161, -36890548, 47614007, 9359807, -12197707, 2289218, -11496554, -36039071, 40973988],
    [-57735098, -52545704, -10791105, -32595581, -37239514, -14821932, -26176752, -12023761, -8030515, -4632122, 10132902, 5976447, 37657200, 22952305, 41506564, 29535416, 5386963, 24350317, -100089918, 18138721, -184217590, 5340792, -157969971, -87952340, 9793599, -765578, 31968515, 85298051, 54991688, 172243221, 248484259, 310204013, 77115064, 303568289, 223196565, 115345642, 13125420, -83333103, -152827821, -288882722, -306203251, -125345399, -271100483, -161288907, -37203007, -12230993, 82846698, 126451353, 31140660, -116912231, -293739256, -78317655, -153599842, -64898030, -36570573, 4555887, 72504417, 187163937, 239419731, 266314816, 10837276, 95098092, 6894496, 1005022, 53775138, 16826608, 22605487, 24735790, 47637630, -52343840, 27431956, -29104846, 25710748, -36472862, 14216342, -48679159, -38868380, -12972949, 6335077, 3448859, -8216272, -1565516, -3832185, 4288525, -11768210, 21558588, 9876277, -48059610, -23385023, 8881992, 11464341, 47844862, -394063, -34834332, 1264868, -18118320, 21690659, -1481764],
    [-128871568, -112950124, 5663988, -51523501, -1147830, 2397665, 48992692, 36825050, 67064841, 69765301, 78689170, 104208791, 121500330, 114348136, 150593365, 100088844, 113066088, 67744519, 15244986, 34021510, -89988155, -13302588, -164038760, -171863116, -80993420, -148682104, -64628520, -97722317, -31428423, -48418240, -6423124, 32023276, -26640608, 59505698, 50902879, 29287382, 21079699, -6153614, -7209103, 4943507, 6431713, -54011361, 62181463, 42259257, 103782516, 92682173, 40757092, -26362509, -83848499, 23556822, 126148558, 14059575, -93816044, 107247481, -83128018, 118217901, -103957536, 46356656, -52192443, -115814867, -194418137, -68971806, -47651588, -25894358, 23361401, -7205881, -13700946, 70847633, -163089572, 16907139, 25989921, 2406255, 52399675, 16374563, 50462644, -12314745, -10747082, 15202037, 6433861, 41834055, -34687230, -56381109, -25536802, 18031346, 41035191, 7811472, 24966645, 1044751, -5930276, -4533338, 4938139, 23840290, 7225209, -16425029, -8337605, -35029753, 4377645, 28842853],
    [24471650, 20683489, 55679956, 48318, -94652489, -12940737, 44304735, -19905026, 82404316, -20970178, 23928337, -6864432, 50906100, 15423228, 151310624, 28981366, 151209692, 31275952, 175645909, 17752174, 114208549, -1877974, 24677808, -17546015, -7569880, -72110353, -17088601, -115207129, -27422292, -115040699, -133776420, -104050952, -20878910, -110899277, -103409928, -88888643, -87676389, -58736899, -71312563, -74064564, -24713242, -5553393, -82660941, -70215199, -74840879, -33707977, 21065741, 74559558, 31848256, -1595580, -57066157, 64447058, -7726646, 58182848, 6602438, 55704652, 38320772, 105111808, 54452669, 168507673, 34920232, 43415677, 11420318, -19388556, 9745281, 22433688, 31078383, -13957570, 51198158, -24407225, 14853071, -56844966, -15203111, -106300, -3299609, -2163590, 5178657, -1756642, 1991791, -13377749, -2124935, 9511205, 19530290, -5691905, -27705760, 35119948, -5380520, 6851547, -2989297, -14169097, 1124208, -8564165, -22916872, -35056597, -29251949, -7459284, 28214714, 34483219],
    [-16765405, -9178345, 58813135, -17874580, -54298050, -33018635, 7948911, -39701604, 15262166, -43033425, -51942261, -20582557, -18034568, 31471373, 89134530, 57717918, 104441793, 41843719, 70469676, -11616813, -24717537, -61253750, -60946660, -25929791, -38956427, 17827336, -15807627, 46084999, -5706938, 70204462, 70414915, 78942573, 7074885, 22801981, -20743618, -52472689, -67157182, -60088740, -38421704, -11949673, 4363687, 82479478, 84073985, 32511829, -27236535, -10641855, -46170898, -84051436, 17969069, 21888227, 39961449, -48920751, -25403658, -45315126, 25587268, -77306190, 25118042, -78448651, -55938728, -14851997, 28454158, 124240519, 83711060, 47080358, -24887188, -239444, -50578609, -22810571, 1672890, 57664231, -78565689, 16781511, -25686052, 15679852, -15359877, 54933705, 35812511, -27865748, -42045582, -34342558, 9497246, 33421288, -9874130, -15443629, 8948564, 42326903, -10084583, 86973, -31255551, -11781095, -6617471, 14525579, 10609643, 3300682, 26101590, -12028056, 23366770, -28673202],
    [-138348413, -114479132, -98646809, -35332548, 15059229, 16997333, 45670535, 47546362, 65850439, 71710921, 116969139, 84909356, 81593641, 54701777, 2273111, 16910360, -55769077, -19849191, -90356448, -28571196, -57127360, -15445776, -20415053, -12618614, -14890652, 19075024, 6920266, 50243601, 16789027, 47045998, 16824461, -38693360, -22075058, -60866129, -61015379, -57127360, -40155797, -16297253, 7835094, 24845312, 57210038, 44256417, -11536282, 15032, -59798830, -24326695, -2715493, 95336463, 7933878, -27300960, -68081674, 34424163, 41576357, -8705899, 26405459, 17886391, 27797028, -8675834, -15316927, -1906965, 64997888, 20739323, 21269752, -6779606, -34877282, 20056424, -29635274, -14557792, 52787296, 31411243, -37883759, 8410620, -12968654, 8698383, -38606387, 16554951, 23184233, 10039486, -13318694, -31273804, 970663, 22573274, 4685809, -7160784, -15578920, 8257075, 10798622, 2340757, -1219771, -69793, -15333033, -10962904, -8972187, 5959267, 6964289, 8206609, -2462090, -3411278],
    [30354681, 19717121, 36737003, -11266773, 30908732, -27284853, -51930450, -32874753, -80000208, -33340757, -72526965, -13607530, -29590177, 18202071, -25777320, 29094108, -11538430, 19830938, -44862007, -10631118, -76664093, -37516539, -73618961, -51274393, -38001871, -34565897, -47829830, -32701881, -48308718, -30690763, -7231651, 6365142, -15868830, 3687229, 4289599, 5278515, 5393405, 6258841, 17700634, 24925843, 37468221, 43413529, 36470715, 30487825, 385473, 15109695, 34950296, 98545877, 31662499, 9598178, -6731288, 42684459, 64331094, 59082644, 56376814, 24979530, 50025632, 31898722, 52515639, -10475425, 30806727, -2728378, 29397977, -2603824, -10130754, -27917287, -21438329, -4938139, 53299470, 1127429, 5638218, -28133110, 27889370, 33167885, 808528, -700080, -644245, -8316130, -19747186, -23276575, -4985383, 11060615, 4007204, -21742198, -23500987, 4209068, 24199993, -8475044, -3129957, -1551557, 2777770, 14512694, 24048596, 2920578, -53610856, -55604794, -19726785, 51010253],
    [71352292, 44474386, 25234007, -11915313, -36798206, -36903433, -8822937, -38022272, 3617436, -26555783, 11815455, 11484743, 34619584, 22565758, 39306467, 8541616, 1664300, -15582141, -29174639, -37532645, -48986249, -29295972, -17017734, 11071352, 26898306, 12685186, 22009560, 10864120, 22476638, 20984136, 23802709, 11070278, 19801947, -26989574, -30906585, -20731807, -12116103, 12568148, 26403311, 36603859, 16164109, -10345502, 3885872, -8385924, -13872744, -50522774, -23961623, 60148869, -7655779, -649614, -31588411, -12535936, 11624329, 20260434, 5295695, -692563, -21966610, -21527450, -30423401, -8227010, -6621766, 11597485, -24837796, -18734647, 48917530, 55375013, 26285200, 1584843, -46065672, -77549929, 6488622, 12520903, 10470057, -31271657, 10863046, 11714523, 34448859, 29593398, 23595477, -11043435, -27342836, -64088428, -37156836, 46552077, 51468741, -2084133, -8296803, -13725642, -16302622, -4782446, 16131897, 15137612, 5750961, 4938139, -10546292, -3483218, 2813204, -1901597],
    [-43514461, -32702955, -5441724, -10181220, 8439611, -3157875, -7863011, -1091995, -15321222, -1610613, -19292993, -4747013, -25997437, -5027259, -28138478, -1389422, -14535243, 6338298, 5257040, 10429254, 15077483, -1741609, -6416681, -20523501, -24449101, -16100759, -7085622, -4219805, 12756053, 3078418, 3027952, -2597382, 8884140, -4986457, -3339337, -274878, 3244848, 4568771, 3671123, 6589554, 7503308, -2246268, 21255793, 22005265, 10747082, -3976066, -15586436, -15692737, -1427003, 21512417, 35806069, 26579405, -2459943, -14008036, -30924838, 4239133, 8252780, 27305255, 41974715, 57773753, 44416404, 17148731, -12992276, -12508019, 1826435, 19896436, 42167989, -6780680, -19468013, -11422466, -16908213, 32264868, -29942365, -23924042, -3403762, 27456652, 33831457, 1494649, 240518, -11647951, -9940702, -46113990, -3934190, 21648783, 31792422, -11682311, -26598732, -987843, -5098126, 8231305, 9742060, 4180077, -5262409, -2207613, -3809636, -4067334, -12681965, 6795712],
    [-3165391, -3039763, 624918, -2768106, -1537598, -2290291, 65498, -2090575, 254477, -1696512, -1145683, -919123, -1797444, 337155, -214748, 1155346, 470299, 1711544, 1432372, 2203318, 1391569, 2175401, 1566589, 1352915, 1943473, 986769, 1420560, 382252, 779537, -213675, -214748, 27917, 484258, 185757, 494995, 479963, 529355, 605590, 358630, 35433, -169651, -184684, -417686, -676457, -789200, -74088, 734439, 2219424, 345745, -13959, -925565, -898722, 545461, 546535, 2246268, 594853, 1398012, 245887, -433792, -2873333, -2261300, -2980707, -936303, 1057636, 345745, -1699733, 1009317, 2289218, 623844, -1332514, 59056, -370441, -715112, -632434, -429497, 1956358, 2561948, -464930, -2352568, -1741609, 3026878, -1269163, -467078, 400506, 421980, 1376537, 992137, -2389076, -2690797, 4328253, -810675, -899796, -737661, 10737, 3241627, -2159295, -674310, 531502],
    [-385473, -229781, -319975, -228707, 128849, -234076, -138513, -200790, -75162, -85899, 406948, 40802, 360777, 150324, -114890, 153545, -358630, 88047, -1072668, 163209, -1056562, 477815, -114890, 225486, 541166, 98784, -181462, -149250, -1036161, -641024, -591632, -690416, -2093797, -477815, -397284, -331786, -70867, -298500, -127775, -426276, -659277, -28991, -39728, 111669, 323196, 326417, -373662, -922344, 410169, 699006, 825707, -960999, -413391, -94489, 660351, 394063, 467078, 138513, 559419, -670015, 1202591, 1789928, 3265249, 4626754, 3522947, 614180, -463856, 561567, -1574106, -1074816, 679679, -591632, -1065152, -2354716, -1989644, -1480690, -41876, 1836099, 2114198, 2073395, 2304250, -594853, -1201517, -1147830, -1660005, -2187212, -880468, 151398, 1531156, 3030099, -39728, 312459, -545461, -1821066, -545461, -1212255, 516470, 881542],
    [1176821, 1170379, 1028645, 1166084, 3030099, 1088774, -292058, 1050119, -1302449, 1044751, -387621, 1373316, 482110, 1902670, -382252, 2181843, 414464, 2276333, 185757, 1854352, 336081, 995359, 5369, -56908, -264141, 180389, -428423, 258772, -434865, -70867, 240518, -206158, -1063004, -435939, -629213, -766652, -783832, -1018981, -892279, -858993, -1157494, -1076963, -271657, -241592, -391916, -705448, -532576, -70867, -472446, -1279900, -823560, -532576, 489626, -1704028, 4295, -715112, 680752, -783832, 45097, -1257352, 337155, -1556926, -616328, -747324, -906238, -1078037, -992137, -1821066, -154619, -616328, 288837, 1968169, 851477, 374736, -59056, 1344325, 1580548, 51540, -340376, -1309965, -128849, -1648194, 238371, 749472, 417686, -974958, 79457, 835371, 1386201, 2048699, 202937, -195421, -1263794, -2210834, -1217623, 492847, 1797444, 421980],
    [280247, 8590, -360777, -184684, -38655, -164282, 31139, -112743, 105227, -26844, 290984, 159988, 270583, 44023, 141734, -76236, 9664, -41876, -321049, 120259, -554051, 293132, -525060, -514322, 290984, -540092, 214748, -302795, 117038, -137439, 133144, -113817, -1169305, -212601, -508954, -706522, -687195, -607738, -284542, 123480, -1088774, -1669669, 398358, -346819, 1635309, -159987, 299574, -957778, 1287416, 564788, 548682, -522912, 2426657, -93416, 1669669, -199716, 1284195, 215822, 443455, -16106, -158914, 248034, -425202, -373662, 464930, 486405, 326418, 211527, -430570, -82678, 466004, 1610613, 244813, -749472, -412317, -734439, -866510, -1140314, -772020, -125628, 673236, 1134945, 1170379, 1540820, 280247, -1088774, 162135, -340376, -1030792, -932008, -296353, -616328, -70867, 697932, 968515, 430571, -31138, -601295],
    [75162, 164282, 502511, 208306, 571231, 159988, -234076, 122407, -466004, 118112, -369367, 220117, -55835, 453119, -75162, 619549, 190052, 682900, 122407, 521839, -18254, 186831, -199716, -156766, -191126, -32212, -200790, 57982, -105227, 82678, 164282, 152471, -169651, -48318, -146029, -118112, -77309, -91268, 12885, -68719, 184684, 319975, 21475, 161061, -409096, -197569, -234076, 207232, 133144, -293132, -463856, 329639, -332860, 12885, -660351, -46171, -573378, -236223, -215822, -406948, -118112, -550830, -371515, -474594, 180389, 717260, 951335, 442382, 795643, 201863, -140660, -471373, -1039382, -1084479, -960999, -308164, 52613, 283468, 492847, 671089, 808528, 616328, 539018, 25770, -343597, -520765, -158914, -292058, -580894, -657130, -2148, 231928, 612033, 546535, 252329, 309238, -53687, -467078],
]

XHEX = [
    '0x1.95c1908000000p-9', '0x1.9ed20a8000000p-9', '0x1.b18faa8000000p-9', '0x1.c526098000000p-9',
    '0x1.d99ef28000000p-9', '0x1.f1c2844000000p-9', '0x1.02b0e48000000p-8', '0x1.0ce3898000000p-8',
    '0x1.146b0ec000000p-8', '0x1.20e7fc4000000p-8', '0x1.2df5578000000p-8', '0x1.38220ec000000p-8',
    '0x1.480a9d0000000p-8', '0x1.56dc978000000p-8', '0x1.626a244000000p-8', '0x1.726d23c000000p-8',
    '0x1.7ee876c000000p-8', '0x1.9035010000000p-8', '0x1.a2499e0000000p-8', '0x1.b52f574000000p-8',
    '0x1.c8ef9f4000000p-8', '0x1.dd94560000000p-8', '0x1.f327cd4000000p-8', '0x1.04da674000000p-7',
    '0x1.10a3500000000p-7', '0x1.1cf484c000000p-7', '0x1.29d42e0000000p-7', '0x1.3748bb8000000p-7',
    '0x1.41c5e44000000p-7', '0x1.4c9d878000000p-7', '0x1.5ba4684000000p-7', '0x1.6b59140000000p-7',
    '0x1.7bc3654000000p-7', '0x1.8ceb908000000p-7', '0x1.9eda298000000p-7', '0x1.b198274000000p-7',
    '0x1.c52ee88000000p-7', '0x1.d9a8384000000p-7', '0x1.ef0e528000000p-7', '0x1.02b5f50000000p-6',
    '0x1.0e66164000000p-6', '0x1.1a9d65c000000p-6', '0x1.2761fdc000000p-6', '0x1.34ba40c000000p-6',
    '0x1.42acdb0000000p-6', '0x1.5140c54000000p-6', '0x1.607d494000000p-6', '0x1.706a044000000p-6',
    '0x1.810eed4000000p-6', '0x1.9274560000000p-6', '0x1.a4a2f0c000000p-6', '0x1.b7a3d4c000000p-6',
    '0x1.cb80820000000p-6', '0x1.e042e54000000p-6', '0x1.f5f5618000000p-6', '0x1.0651670000000p-5',
    '0x1.122b40c000000p-5', '0x1.1e8e2a8000000p-5', '0x1.2b80558000000p-5', '0x1.39083ac000000p-5',
    '0x1.472c9e0000000p-5', '0x1.55f4914000000p-5', '0x1.656777c000000p-5', '0x1.758d0a0000000p-5',
    '0x1.866d5c4000000p-5', '0x1.9810dd0000000p-5', '0x1.aa805d8000000p-5', '0x1.bdc5170000000p-5',
    '0x1.d1e8a8c000000p-5', '0x1.e6f5258000000p-5', '0x1.fcf5134000000p-5', '0x1.09f9b98000000p-4',
    '0x1.15fde00000000p-4', '0x1.228d004000000p-4', '0x1.2fad608000000p-4', '0x1.3d6591c000000p-4',
    '0x1.4bbc708000000p-4', '0x1.5ab9254000000p-4', '0x1.6a63304000000p-4', '0x1.8083280000000p-4',
    '0x1.97fceb4000000p-4', '0x1.b0e5994000000p-4', '0x1.cb5396c000000p-4', '0x1.d923f48000000p-4',
    '0x1.e75ead8000000p-4', '0x1.f606f2c000000p-4', '0x1.0290084000000p-3', '0x1.0a56b58000000p-3',
    '0x1.1259414000000p-3', '0x1.1a99784000000p-3', '0x1.231934c000000p-3', '0x1.2bda618000000p-3',
    '0x1.34def58000000p-3', '0x1.3e28f4c000000p-3', '0x1.47ba7a4000000p-3', '0x1.5195a90000000p-3',
    '0x1.5bbcbb0000000p-3', '0x1.6631f88000000p-3', '0x1.70f7ba4000000p-3', '0x1.7c10698000000p-3',
    '0x1.877e888000000p-3', '0x1.9344a64000000p-3', '0x1.9f656ac000000p-3', '0x1.abe38f4000000p-3',
    '0x1.b8c1e14000000p-3', '0x1.c6034a0000000p-3', '0x1.d3aac1c000000p-3', '0x1.e1bb54c000000p-3',
    '0x1.f038320000000p-3', '0x1.ff24958000000p-3', '0x1.0741ef8000000p-2', '0x1.0f2cc58000000p-2',
    '0x1.17548d0000000p-2', '0x1.24068ac000000p-2', '0x1.314c3bc000000p-2', '0x1.3f2c578000000p-2',
    '0x1.48c5ab8000000p-2', '0x1.52a8e30000000p-2', '0x1.5cd83fc000000p-2', '0x1.6756028000000p-2',
    '0x1.77aadc4000000p-2', '0x1.82f71dc000000p-2', '0x1.8e9a62c000000p-2', '0x1.9a9735c000000p-2',
    '0x1.a6f05cc000000p-2', '0x1.b3a8964000000p-2', '0x1.c0c2b34000000p-2', '0x1.ce41be0000000p-2',
    '0x1.e344168000000p-2', '0x1.f1ccbe8000000p-2', '0x1.0062aac000000p-1', '0x1.0c09ad0000000p-1',
    '0x1.14194d8000000p-1', '0x1.20a5b5c000000p-1', '0x1.2953fe8000000p-1', '0x1.32451f8000000p-1',
    '0x1.40308d8000000p-1', '0x1.49d1b2c000000p-1', '0x1.53bcfd4000000p-1', '0x1.5caf518000000p-1',
    '0x1.68fb27c000000p-1', '0x1.75b60e4000000p-1', '0x1.82e3d54000000p-1', '0x1.9788f5c000000p-1',
    '0x1.a99401c000000p-1', '0x1.b895fb4000000p-1', '0x1.c81f8a8000000p-1', '0x1.cc17a54000000p-1',
    '0x1.d0188f4000000p-1', '0x1.d4227d0000000p-1', '0x1.d835540000000p-1', '0x1.dc51498000000p-1',
    '0x1.e0765d8000000p-1', '0x1.e4a4ab0000000p-1', '0x1.e8dc4ec000000p-1', '0x1.ed1d654000000p-1',
    '0x1.f167ef0000000p-1', '0x1.f5bc098000000p-1', '0x1.fa19b3c000000p-1', '0x1.fe812b8000000p-1',
    '0x1.ffc24d0000000p-1', '0x1.001ee10000000p+0', '0x1.0179388000000p+0', '0x1.04a3bfc000000p+0',
    '0x1.05f9520000000p+0', '0x1.079b804000000p+0', '0x1.0940478000000p+0', '0x1.09659c4000000p+0',
    '0x1.09b572c000000p+0', '0x1.0a8d974000000p+0', '0x1.0bb5de0000000p+0', '0x1.0cdf6ec000000p+0',
    '0x1.0e75e14000000p+0', '0x1.0f42020000000p+0', '0x1.100ec90000000p+0', '0x1.11549e0000000p+0',
    '0x1.11f81d4000000p+0', '0x1.124a020000000p+0', '0x1.129bf34000000p+0', '0x1.13481e8000000p+0',
    '0x1.139aba4000000p+0', '0x1.13f3fc4000000p+0', '0x1.1526b88000000p+0', '0x1.165abe8000000p+0',
    '0x1.1790210000000p+0', '0x1.18c6e00000000p+0', '0x1.198ab30000000p+0', '0x1.1a4f244000000p+0',
    '0x1.1b140e4000000p+0', '0x1.1b32c9c000000p+0', '0x1.1bd9838000000p+0', '0x1.1c4ea5c000000p+0',
    '0x1.1cfeca8000000p+0', '0x1.1daf404000000p+0', '0x1.1e4de0c000000p+0', '0x1.1eecce8000000p+0',
    '0x1.202bb94000000p+0', '0x1.216c008000000p+0', '0x1.22ada44000000p+0', '0x1.23f0b84000000p+0',
    '0x1.25353d8000000p+0', '0x1.25d807c000000p+0', '0x1.267b1ec000000p+0', '0x1.275e238000000p+0',
    '0x1.27acf18000000p+0', '0x1.27c25c0000000p+0', '0x1.28c871c000000p+0', '0x1.29cf6e4000000p+0',
    '0x1.2a96448000000p+0', '0x1.2b5da34000000p+0', '0x1.2cedcf0000000p+0', '0x1.2dfbf30000000p+0',
    '0x1.2f0af44000000p+0', '0x1.301afe8000000p+0', '0x1.30a34b4000000p+0', '0x1.312be54000000p+0',
    '0x1.3156d04000000p+0', '0x1.3230690000000p+0', '0x1.3384cbc000000p+0', '0x1.342f794000000p+0',
    '0x1.3585fa0000000p+0', '0x1.3631cd4000000p+0', '0x1.36de028000000p+0', '0x1.378a998000000p+0',
    '0x1.38731d8000000p+0', '0x1.38d4850000000p+0', '0x1.3915188000000p+0', '0x1.395c578000000p+0',
    '0x1.3a43660000000p+0', '0x1.3ab7314000000p+0', '0x1.3c138cc000000p+0', '0x1.3d3622c000000p+0',
    '0x1.3e59ab8000000p+0', '0x1.3fb82b4000000p+0', '0x1.406b5b0000000p+0', '0x1.411ed78000000p+0',
    '0x1.42871b0000000p+0', '0x1.43ed994000000p+0', '0x1.45559f8000000p+0', '0x1.46bf2d8000000p+0',
    '0x1.482a5d4000000p+0', '0x1.491af24000000p+0', '0x1.4a0c174000000p+0', '0x1.4afdffc000000p+0',
    '0x1.4b5f860000000p+0', '0x1.4ba7fc4000000p+0', '0x1.4bf0acc000000p+0', '0x1.4ceb524000000p+0',
    '0x1.4de6d1c000000p+0', '0x1.4ea0260000000p+0', '0x1.4f59f70000000p+0', '0x1.501429c000000p+0',
    '0x1.50cea30000000p+0', '0x1.5189994000000p+0', '0x1.52450cc000000p+0', '0x1.53bcfd4000000p+0',
    '0x1.5536900000000p+0', '0x1.56b1e10000000p+0', '0x1.582eb80000000p+0', '0x1.59ad4e0000000p+0',
    '0x1.5a20d1c000000p+0', '0x1.5a9468c000000p+0', '0x1.5b26250000000p+0', '0x1.5b95868000000p+0',
    '0x1.5c646e0000000p+0', '0x1.5d4d760000000p+0', '0x1.5e822c8000000p+0', '0x1.5fb817c000000p+0',
    '0x1.607b55c000000p+0', '0x1.613ef4c000000p+0', '0x1.620312c000000p+0', '0x1.62c7918000000p+0',
    '0x1.638c8f4000000p+0', '0x1.6451ee0000000p+0', '0x1.6517ad4000000p+0', '0x1.65ddec0000000p+0',
    '0x1.66eb97c000000p+0', '0x1.67f9e18000000p+0', '0x1.690226c000000p+0', '0x1.6a0b140000000p+0',
    '0x1.6b14c88000000p+0', '0x1.6c1f644000000p+0', '0x1.6db4028000000p+0', '0x1.6f4a814000000p+0',
    '0x1.70e2c04000000p+0', '0x1.71af7fc000000p+0', '0x1.727cbf8000000p+0', '0x1.734b264000000p+0',
    '0x1.73b27dc000000p+0', '0x1.74e9594000000p+0', '0x1.75b9258000000p+0', '0x1.7610d78000000p+0',
    '0x1.7756f50000000p+0', '0x1.78f69f8000000p+0', '0x1.7a997f0000000p+0', '0x1.7c3e634000000p+0',
    '0x1.7de4e38000000p+0', '0x1.7eb8e5c000000p+0', '0x1.7f8d694000000p+0', '0x1.80624b0000000p+0',
    '0x1.8137ae0000000p+0', '0x1.820d92c000000p+0', '0x1.82e3d54000000p+0', '0x1.83ba994000000p+0',
    '0x1.8491df0000000p+0', '0x1.8569820000000p+0', '0x1.870c2f4000000p+0', '0x1.87d6f64000000p+0',
    '0x1.89248b4000000p+0', '0x1.8a7353c000000p+0', '0x1.8b1b1d4000000p+0', '0x1.8c6b7a4000000p+0',
    '0x1.8df079c000000p+0', '0x1.8faab1c000000p+0', '0x1.9166f28000000p+0', '0x1.9245c30000000p+0',
    '0x1.9404eb0000000p+0', '0x1.94e51b4000000p+0', '0x1.95c5f58000000p+0', '0x1.96a72a4000000p+0',
    '0x1.9788e18000000p+0', '0x1.986b1b4000000p+0', '0x1.994dd7c000000p+0', '0x1.9b14d80000000p+0',
    '0x1.9b762fc000000p+0', '0x1.9d2726c000000p+0', '0x1.9ed9be8000000p+0', '0x1.a08e204000000p+0',
    '0x1.a168ed4000000p+0', '0x1.a32c7bc000000p+0', '0x1.a4152e8000000p+0', '0x1.a4fe63c000000p+0',
    '0x1.a5e81bc000000p+0', '0x1.a7bd144000000p+0', '0x1.a8a8290000000p+0', '0x1.aa3bdfc000000p+0',
    '0x1.aae4004000000p+0', '0x1.ac34f3c000000p+0', '0x1.ad86f1c000000p+0', '0x1.aeda274000000p+0',
    '0x1.afeeeec000000p+0', '0x1.b10465c000000p+0', '0x1.b1f4c10000000p+0', '0x1.b2e59f0000000p+0',
    '0x1.b3d6ff4000000p+0', '0x1.b4c9104000000p+0', '0x1.b5bb760000000p+0', '0x1.b6ae5e0000000p+0',
    '0x1.b89612c000000p+0', '0x1.ba7fa2c000000p+0', '0x1.bc6b6bc000000p+0', '0x1.be596e4000000p+0',
    '0x1.c0497a0000000p+0', '0x1.c14659c000000p+0', '0x1.c243c4c000000p+0', '0x1.c3b8f64000000p+0',
    '0x1.c52f39c000000p+0', '0x1.c6a6c08000000p+0', '0x1.c81f8a8000000p+0', '0x1.ca1a874000000p+0',
    '0x1.cc17bec000000p+0', '0x1.ce16fd0000000p+0', '0x1.d018a94000000p+0', '0x1.d18f1f4000000p+0',
    '0x1.d306b7c000000p+0', '0x1.d47fa7c000000p+0', '0x1.d5f9ba8000000p+0', '0x1.d7a627c000000p+0',
    '0x1.d93b7b8000000p+0', '0x1.da423f4000000p+0', '0x1.dc51498000000p+0', '0x1.de62c48000000p+0',
    '0x1.e076794000000p+0', '0x1.e28c678000000p+0', '0x1.e4a4c78000000p+0', '0x1.e6bf608000000p+0',
    '0x1.e8dc6b8000000p+0', '0x1.ea24590000000p+0', '0x1.eb6d16c000000p+0', '0x1.ecea1cc000000p+0',
    '0x1.ee684cc000000p+0', '0x1.efe76b8000000p+0', '0x1.f167ef0000000p+0', '0x1.f390c28000000p+0',
    '0x1.f5bc098000000p+0', '0x1.f7e9868000000p+0', '0x1.fa19b3c000000p+0', '0x1.fc4c16c000000p+0',
    '0x1.fd66430000000p+0', '0x1.ff9c91c000000p+0', '0x1.00a35e8000000p+1', '0x1.0180370000000p+1',
    '0x1.029d5c4000000p+1', '0x1.032be98000000p+1', '0x1.03bad2c000000p+1', '0x1.0449f84000000p+1',
    '0x1.04d97a4000000p+1', '0x1.056937c000000p+1', '0x1.05f9520000000p+1', '0x1.071c914000000p+1',
    '0x1.0840e8c000000p+1', '0x1.09669b0000000p+1', '0x1.0a8da88000000p+1', '0x1.0be4010000000p+1',
    '0x1.0cb78dc000000p+1', '0x1.0d8bdd8000000p+1', '0x1.0e60cd8000000p+1', '0x1.0f365dc000000p+1',
    '0x1.1063cd4000000p+1', '0x1.10fb150000000p+1', '0x1.122a7cc000000p+1', '0x1.12c29c8000000p+1',
    '0x1.13f3fc4000000p+1', '0x1.14bd3f0000000p+1', '0x1.158713c000000p+1', '0x1.1725b18000000p+1',
    '0x1.178dc60000000p+1', '0x1.18c6cd0000000p+1', '0x1.19fefbc000000p+1', '0x1.1b3860c000000p+1',
    '0x1.1c73228000000p+1', '0x1.1daf404000000p+1', '0x1.1eecbac000000p+1', '0x1.202bb94000000p+1',
    '0x1.216bec4000000p+1', '0x1.22ada44000000p+1', '0x1.2426b48000000p+1', '0x1.250c880000000p+1',
    '0x1.25f31f4000000p+1', '0x1.26da510000000p+1', '0x1.27c2710000000p+1', '0x1.290b1f0000000p+1',
    '0x1.2a55538000000p+1', '0x1.2ba0e3c000000p+1', '0x1.2cedcf0000000p+1', '0x1.2dc2454000000p+1',
    '0x1.2e9737c000000p+1', '0x1.2f6cd24000000p+1', '0x1.30be0d0000000p+1', '0x1.31393b4000000p+1',
    '0x1.3230690000000p+1', '0x1.32da800000000p+1', '0x1.3384cbc000000p+1', '0x1.34da88c000000p+1',
    '0x1.3631cd4000000p+1', '0x1.378a998000000p+1', '0x1.38e4ee4000000p+1', '0x1.3a409b8000000p+1',
    '0x1.3b9dd08000000p+1', '0x1.3cfcbdc000000p+1', '0x1.3e20b8c000000p+1', '0x1.3f460ac000000p+1',
    '0x1.4015928000000p+1', '0x1.40e593c000000p+1', '0x1.41b60e4000000p+1', '0x1.433a1c8000000p+1',
    '0x1.44a1780000000p+1', '0x1.455585c000000p+1', '0x1.46bf2d8000000p+1', '0x1.4774944000000p+1',
    '0x1.4924d80000000p+1', '0x1.4a20348000000p+1', '0x1.4b1c3ec000000p+1', '0x1.4c18f64000000p+1',
    '0x1.4cff940000000p+1', '0x1.4de6d1c000000p+1', '0x1.4f59dbc000000p+1', '0x1.50cea30000000p+1',
    '0x1.5244f14000000p+1', '0x1.53bcfd4000000p+1', '0x1.5536900000000p+1', '0x1.55f407c000000p+1',
    '0x1.57701bc000000p+1', '0x1.582eb80000000p+1', '0x1.59ad4e0000000p+1', '0x1.5b6afc4000000p+1',
    '0x1.5cd881c000000p+1', '0x1.5e476d4000000p+1', '0x1.5fb7fa0000000p+1', '0x1.613f12c000000p+1',
    '0x1.62c7afc000000p+1', '0x1.6451cf8000000p+1', '0x1.6517cc0000000p+1', '0x1.66a4aa0000000p+1',
    '0x1.6833484000000p+1', '0x1.69c3a64000000p+1', '0x1.6b55c4c000000p+1', '0x1.6ce9634000000p+1',
    '0x1.6db4028000000p+1', '0x1.6f4a60c000000p+1', '0x1.70e2c04000000p+1', '0x1.727c9e4000000p+1',
    '0x1.742e688000000p+1', '0x1.75c4db4000000p+1', '0x1.775cedc000000p+1', '0x1.78f69f8000000p+1',
    '0x1.7a997f0000000p+1', '0x1.7c3e634000000p+1', '0x1.7de506c000000p+1', '0x1.7f8d694000000p+1',
    '0x1.80b83bc000000p+1', '0x1.81e40a0000000p+1', '0x1.82fa414000000p+1', '0x1.8411798000000p+1',
    '0x1.852921c000000p+1', '0x1.8641cb8000000p+1', '0x1.87f375c000000p+1', '0x1.89a7278000000p+1',
    '0x1.8b5c96c000000p+1', '0x1.8d140e0000000p+1', '0x1.8e6d2c4000000p+1', '0x1.8fc7704000000p+1',
    '0x1.91228c4000000p+1', '0x1.927f1ac000000p+1', '0x1.9404c3c000000p+1', '0x1.95c5cdc000000p+1',
    '0x1.9788e18000000p+1', '0x1.994e000000000p+1', '0x1.9b14d80000000p+1', '0x1.9b7d5d0000000p+1',
    '0x1.9d2c750000000p+1', '0x1.9edd260000000p+1', '0x1.a08fc2c000000p+1', '0x1.a2444c0000000p+1',
    '0x1.a393dac000000p+1', '0x1.a4e4854000000p+1', '0x1.a60f054000000p+1', '0x1.a73a810000000p+1',
    '0x1.a866f98000000p+1', '0x1.a994178000000p+1', '0x1.ab6cfa0000000p+1', '0x1.ad47e68000000p+1',
    '0x1.af25370000000p+1', '0x1.b104388000000p+1', '0x1.b2b1a04000000p+1', '0x1.b460380000000p+1',
    '0x1.b610b60000000p+1', '0x1.b7c2be4000000p+1', '0x1.b98a820000000p+1', '0x1.bb75758000000p+1',
    '0x1.bc6b9b8000000p+1', '0x1.be599e4000000p+1', '0x1.c049aa8000000p+1', '0x1.c23bbfc000000p+1',
    '0x1.c4303f8000000p+1', '0x1.c626c80000000p+1', '0x1.c81fbcc000000p+1', '0x1.c9331f8000000p+1',
    '0x1.ca476a8000000p+1', '0x1.cc44d2c000000p+1', '0x1.cd8a924000000p+1', '0x1.ced151c000000p+1',
    '0x1.d018a94000000p+1', '0x1.d21c904000000p+1', '0x1.d4227d0000000p+1', '0x1.d62ad8c000000p+1',
    '0x1.d835394000000p+1', '0x1.da050d8000000p+1', '0x1.dbd6bf8000000p+1', '0x1.ddaa504000000p+1',
    '0x1.df7fbf8000000p+1', '0x1.e076418000000p+1', '0x1.e28c678000000p+1', '0x1.e4a48ec000000p+1',
    '0x1.e6bf274000000p+1', '0x1.e8dc31c000000p+1', '0x1.e9ebcd8000000p+1', '0x1.ec0c4a8000000p+1',
    '0x1.ed1d2ac000000p+1', '0x1.ef418e4000000p+1', '0x1.f167ef0000000p+1', '0x1.f35c208000000p+1',
    '0x1.f50980c000000p+1', '0x1.f6b7de4000000p+1', '0x1.f8682c4000000p+1', '0x1.fa19760000000p+1',
    '0x1.fc4c16c000000p+1', '0x1.fd6681c000000p+1', '0x1.ff9c91c000000p+1', '0x1.005c5a4000000p+2',
    '0x1.0179188000000p+2', '0x1.022e2bc000000p+2', '0x1.02e3bd4000000p+2', '0x1.0399cc8000000p+2',
    '0x1.04505a0000000p+2', '0x1.05246ac000000p+2', '0x1.05f9520000000p+2', '0x1.071c700000000p+2',
    '0x1.08410a8000000p+2', '0x1.09669b0000000p+2', '0x1.0a8da88000000p+2', '0x1.0b2179c000000p+2',
    '0x1.0c4a7f4000000p+2', '0x1.0cdf6ec000000p+2', '0x1.0e0a26c000000p+2', '0x1.0f365dc000000p+2',
    '0x1.0f88374000000p+2', '0x1.10a1a28000000p+2', '0x1.11bbee4000000p+2', '0x1.12d7618000000p+2',
    '0x1.13f3fc4000000p+2', '0x1.1513310000000p+2', '0x1.163348c000000p+2', '0x1.177c420000000p+2',
    '0x1.18c6cd0000000p+2', '0x1.19e0960000000p+2', '0x1.1afb620000000p+2', '0x1.1c17300000000p+2',
    '0x1.1ce2e0c000000p+2', '0x1.1daf67c000000p+2', '0x1.1eece28000000p+2', '0x1.202b914000000p+2',
    '0x1.216c14c000000p+2', '0x1.22adcd0000000p+2', '0x1.23b652c000000p+2', '0x1.24c016c000000p+2',
    '0x1.25cac6c000000p+2', '0x1.26d662c000000p+2', '0x1.27c246c000000p+2', '0x1.290af48000000p+2',
    '0x1.29afddc000000p+2', '0x1.2afad54000000p+2', '0x1.2ba0e3c000000p+2', '0x1.2cedcf0000000p+2',
    '0x1.2e216b4000000p+2', '0x1.2f561bc000000p+2', '0x1.308bdfc000000p+2', '0x1.31c36ac000000p+2',
    '0x1.3230690000000p+2', '0x1.33849e0000000p+2', '0x1.342f4b8000000p+2', '0x1.34dab6c000000p+2',
    '0x1.3586284000000p+2', '0x1.36de310000000p+2', '0x1.37d6ea8000000p+2', '0x1.391e544000000p+2',
    '0x1.3a67524000000p+2', '0x1.3bb125c000000p+2', '0x1.3cfc8d4000000p+2', '0x1.3d931fc000000p+2',
    '0x1.3e693bc000000p+2', '0x1.3f3fb48000000p+2', '0x1.4056aa8000000p+2', '0x1.416e5e8000000p+2',
    '0x1.4287340000000p+2', '0x1.431ec38000000p+2', '0x1.43b67c8000000p+2', '0x1.446d4a0000000p+2',
    '0x1.455b814000000p+2', '0x1.464a4a0000000p+2', '0x1.473a0ac000000p+2', '0x1.482a5d4000000p+2',
    '0x1.48db3bc000000p+2', '0x1.498cd9c000000p+2', '0x1.4a3e654000000p+2', '0x1.4af0b08000000p+2',
    '0x1.4badaf4000000p+2', '0x1.4c6b1b8000000p+2', '0x1.4d288a8000000p+2', '0x1.4de6d1c000000p+2',
    '0x1.4ecaac8000000p+2', '0x1.4faf520000000p+2', '0x1.5094564000000p+2', '0x1.5179b84000000p+2',
    '0x1.520a22c000000p+2', '0x1.529b090000000p+2', '0x1.53bcfd4000000p+2', '0x1.544d2b0000000p+2',
    '0x1.54ddd38000000p+2', '0x1.556e868000000p+2', '0x1.55ffb4c000000p+2', '0x1.5690ed8000000p+2',
    '0x1.5722a1c000000p+2', '0x1.57b4600000000p+2', '0x1.5856aec000000p+2', '0x1.58f9970000000p+2',
    '0x1.59ad4e0000000p+2', '0x1.5a6d0e0000000p+2', '0x1.5b2da30000000p+2', '0x1.5bee258000000p+2',
    '0x1.5caf7d8000000p+2', '0x1.5d70c18000000p+2', '0x1.5dd1ef0000000p+2', '0x1.5e93ff4000000p+2',
    '0x1.5f56708000000p+2', '0x1.600ac7c000000p+2', '0x1.6065750000000p+2', '0x1.60bfd8c000000p+2',
    '0x1.6143c68000000p+2', '0x1.61c8170000000p+2', '0x1.6249f44000000p+2', '0x1.634ece0000000p+2',
    '0x1.6412b64000000p+2', '0x1.64d7770000000p+2', '0x1.65de29c000000p+2', '0x1.676b8a8000000p+2',
    '0x1.68fb668000000p+2', '0x1.69c3a64000000p+2', '0x1.6a8c460000000p+2', '0x1.6b55458000000p+2',
    '0x1.6c1f244000000p+2', '0x1.6d120b0000000p+2', '0x1.6e05344000000p+2', '0x1.6f9c478000000p+2',
    '0x1.70914e0000000p+2', '0x1.718694c000000p+2', '0x1.727c9e4000000p+2', '0x1.737edb8000000p+2',
    '0x1.7481fbc000000p+2', '0x1.7689da0000000p+2', '0x1.77bf808000000p+2', '0x1.785b140000000p+2',
    '0x1.78f69f8000000p+2', '0x1.7a67d68000000p+2', '0x1.7bdacd4000000p+2', '0x1.7d4e6d0000000p+2',
    '0x1.7ec4598000000p+2', '0x1.7f8d224000000p+2', '0x1.81378a4000000p+2', '0x1.82e3f94000000p+2',
    '0x1.8491df0000000p+2', '0x1.8641cb8000000p+2', '0x1.87b13b0000000p+2', '0x1.8921a20000000p+2',
    '0x1.8b197f0000000p+2', '0x1.8d140e0000000p+2', '0x1.8ecd8e4000000p+2', '0x1.90887d8000000p+2',
    '0x1.9246110000000p+2', '0x1.9405128000000p+2', '0x1.95f901c000000p+2', '0x1.97aafec000000p+2',
    '0x1.995ebac000000p+2', '0x1.9b14d80000000p+2', '0x1.9c404bc000000p+2', '0x1.9d6cd08000000p+2',
    '0x1.9fc8688000000p+2', '0x1.a244a04000000p+2', '0x1.a415590000000p+2', '0x1.a5e81bc000000p+2',
    '0x1.a7bce8c000000p+2', '0x1.a993c04000000p+2', '0x1.abb8660000000p+2', '0x1.addf1e8000000p+2',
    '0x1.af70e78000000p+2', '0x1.b104388000000p+2', '0x1.b2e5fa0000000p+2', '0x1.b4c9104000000p+2',
    '0x1.b6ae2f8000000p+2', '0x1.b89612c000000p+2', '0x1.ba80014000000p+2', '0x1.bc6b3c4000000p+2',
    '0x1.be593e0000000p+2', '0x1.c006b2c000000p+2', '0x1.c1b51b8000000p+2', '0x1.c321b54000000p+2',
    '0x1.c59e904000000p+2', '0x1.c81f588000000p+2', '0x1.c9e62bc000000p+2', '0x1.cbae2a0000000p+2',
    '0x1.cd781d8000000p+2', '0x1.cf44070000000p+2', '0x1.d018418000000p+2', '0x1.d21c278000000p+2',
    '0x1.d422134000000p+2', '0x1.d62ad8c000000p+2', '0x1.d825af0000000p+2', '0x1.da22440000000p+2',
    '0x1.dc11364000000p+2', '0x1.de423a0000000p+2', '0x1.e076b10000000p+2', '0x1.e28c678000000p+2',
    '0x1.e4a5000000000p+2', '0x1.e6bf998000000p+2', '0x1.e8dc31c000000p+2', '0x1.eafbaf4000000p+2',
    '0x1.ed1d2ac000000p+2', '0x1.ef418e4000000p+2', '0x1.f167ef0000000p+2', '0x1.f494544000000p+2',
    '0x1.f754b10000000p+2', '0x1.fa19f18000000p+2', '0x1.fc4c16c000000p+2', '0x1.fe812b8000000p+2',
    '0x1.005c1ac000000p+3', '0x1.0179188000000p+3', '0x1.027adb8000000p+3', '0x1.037d1ec000000p+3',
    '0x1.0480e54000000p+3', '0x1.05f9520000000p+3', '0x1.071cb2c000000p+3', '0x1.08410a8000000p+3',
    '0x1.0966df0000000p+3', '0x1.0a8da88000000p+3', '0x1.0bb5ef4000000p+3', '0x1.0cdf290000000p+3',
    '0x1.0e0a6d4000000p+3', '0x1.0f36a4c000000p+3', '0x1.108ca38000000p+3', '0x1.11ae19c000000p+3',
    '0x1.12d0444000000p+3', '0x1.13f445c000000p+3', '0x1.1526dd8000000p+3', '0x1.165af68000000p+3',
    '0x1.178ffb4000000p+3', '0x1.1931970000000p+3', '0x1.199cfec000000p+3', '0x1.1ba46e0000000p+3',
    '0x1.1ca96fc000000p+3', '0x1.1eec930000000p+3', '0x1.202b914000000p+3', '0x1.216c14c000000p+3',
    '0x1.22ad7b8000000p+3', '0x1.23f4408000000p+3', '0x1.253c9c0000000p+3', '0x1.267eb6c000000p+3',
    '0x1.27c246c000000p+3', '0x1.290b49c000000p+3', '0x1.2a5528c000000p+3', '0x1.2ba08d0000000p+3',
    '0x1.2cee264000000p+3', '0x1.2e3c990000000p+3', '0x1.2f8c92c000000p+3', '0x1.30dd610000000p+3',
    '0x1.3230690000000p+3', '0x1.33a9554000000p+3', '0x1.359891c000000p+3', '0x1.369113c000000p+3',
    '0x1.378a6ac000000p+3', '0x1.38e51d8000000p+3', '0x1.3a409b8000000p+3', '0x1.3cfcee4000000p+3',
    '0x1.3fbe9ec000000p+3', '0x1.4287340000000p+3', '0x1.42d34e8000000p+3', '0x1.457c38c000000p+3',
    '0x1.46d27d8000000p+3', '0x1.482ac50000000p+3', '0x1.498fb70000000p+3', '0x1.4af60e0000000p+3',
    '0x1.4c5dc98000000p+3', '0x1.4dc7bf4000000p+3', '0x1.4f5a120000000p+3', '0x1.50ced9c000000p+3',
    '0x1.5245288000000p+3', '0x1.552bd10000000p+3', '0x1.569bfb8000000p+3', '0x1.59ad4e0000000p+3',
    '0x1.5caf7d8000000p+3', '0x1.5e32dc4000000p+3', '0x1.613f12c000000p+3', '0x1.62c7ec8000000p+3',
    '0x1.65de29c000000p+3', '0x1.68fb668000000p+3', '0x1.6c1fa40000000p+3', '0x1.6ede3e4000000p+3',
    '0x1.71a25ec000000p+3', '0x1.727d22c000000p+3', '0x1.75b6624000000p+3', '0x1.7755c38000000p+3',
    '0x1.78f69f8000000p+3', '0x1.7a9a094000000p+3', '0x1.7c3dd7c000000p+3', '0x1.7de54d0000000p+3',
    '0x1.7f8d224000000p+3', '0x1.82e3690000000p+3', '0x1.8641cb8000000p+3', '0x1.86e1918000000p+3',
    '0x1.89f7ca0000000p+3', '0x1.8d1375c000000p+3', '0x1.9089184000000p+3', '0x1.9404750000000p+3',
    '0x1.96f1fbc000000p+3', '0x1.9901ff4000000p+3', '0x1.9b14d80000000p+3', '0x1.9cdd67c000000p+3',
    '0x1.9ea8a68000000p+3', '0x1.a0754a4000000p+3', '0x1.a244a04000000p+3', '0x1.a55015c000000p+3',
    '0x1.a8618bc000000p+3', '0x1.a993c04000000p+3', '0x1.ad483f8000000p+3', '0x1.b104ed4000000p+3',
    '0x1.b43ba44000000p+3', '0x1.b895578000000p+3', '0x1.bc6bfac000000p+3', '0x1.c04949c000000p+3',
    '0x1.c3f7448000000p+3', '0x1.c81f588000000p+3', '0x1.cc1824c000000p+3', '0x1.d019114000000p+3',
    '0x1.d422134000000p+3', '0x1.d834cdc000000p+3', '0x1.dd0357c000000p+3', '0x1.e075d24000000p+3',
    '0x1.e4a41d8000000p+3', '0x1.e8dc31c000000p+3', '0x1.ecf79dc000000p+3', '0x1.f167ef0000000p+3',
    '0x1.f5bb900000000p+3', '0x1.fa18fa8000000p+3', '0x1.fe80304000000p+3', '0x1.0179988000000p+4',
    '0x1.03b7030000000p+4', '0x1.05f9520000000p+4', '0x1.077f6f4000000p+4', '0x1.0906f00000000p+4',
    '0x1.0a8da88000000p+4', '0x1.0cdfb48000000p+4', '0x1.0f36a4c000000p+4', '0x1.119274c000000p+4',
    '0x1.13f445c000000p+4', '0x1.165af68000000p+4', '0x1.18c6810000000p+4', '0x1.1b0dca8000000p+4',
    '0x1.1dafb68000000p+4', '0x1.202c318000000p+4', '0x1.22ad7b8000000p+4', '0x1.2534d5c000000p+4',
    '0x1.27c246c000000p+4', '0x1.2a55d44000000p+4', '0x1.2cee264000000p+4', '0x1.2e5140c000000p+4',
    '0x1.30f3188000000p+4', '0x1.32311dc000000p+4', '0x1.34da5ac000000p+4', '0x1.378b260000000p+4',
    '0x1.3a409b8000000p+4', '0x1.3cfc2c8000000p+4', '0x1.3f56c04000000p+4', '0x1.4287340000000p+4',
    '0x1.45551fc000000p+4', '0x1.482ac50000000p+4', '0x1.4b04ea0000000p+4', '0x1.4de6d1c000000p+4',
    '0x1.50ced9c000000p+4', '0x1.54db330000000p+4', '0x1.57d2a6c000000p+4', '0x1.59ad4e0000000p+4',
    '0x1.5caf7d8000000p+4', '0x1.5fb7be4000000p+4', '0x1.62c7ec8000000p+4', '0x1.65de29c000000p+4',
    '0x1.68fa6b4000000p+4', '0x1.6c1ea44000000p+4', '0x1.6dfea4c000000p+4', '0x1.727d22c000000p+4',
    '0x1.75b5550000000p+4', '0x1.78f58d8000000p+4', '0x1.7c3dd7c000000p+4', '0x1.7f8e3e4000000p+4',
    '0x1.82e489c000000p+4', '0x1.8640a58000000p+4', '0x1.89a7278000000p+4', '0x1.8d1375c000000p+4',
    '0x1.9100e98000000p+4', '0x1.9404750000000p+4', '0x1.978931c000000p+4', '0x1.9b13920000000p+4',
    '0x1.9ea8a68000000p+4', '0x1.a2434ec000000p+4', '0x1.a570320000000p+4', '0x1.a993c04000000p+4',
    '0x1.ad46dc0000000p+4', '0x1.b104ed4000000p+4', '0x1.b4c8584000000p+4', '0x1.b896ce0000000p+4',
    '0x1.bc6a7dc000000p+4', '0x1.c04949c000000p+4', '0x1.c3a8d1c000000p+4', '0x1.c81f588000000p+4',
    '0x1.cc168c8000000p+4', '0x1.d019114000000p+4', '0x1.d423ba0000000p+4', '0x1.d8367bc000000p+4',
    '0x1.dc51498000000p+4', '0x1.e0778f8000000p+4', '0x1.e4a5e28000000p+4', '0x1.e8dc31c000000p+4',
    '0x1.ed2913c000000p+4', '0x1.f167ef0000000p+4', '0x1.f5bd758000000p+4', '0x1.fa1ae8c000000p+4',
    '0x1.fe80304000000p+4', '0x1.017898c000000p+5', '0x1.03b7030000000p+5', '0x1.05f9520000000p+5',
    '0x1.0826374000000p+5', '0x1.0a8da88000000p+5', '0x1.0cdfb48000000p+5', '0x1.0f3588c000000p+5',
    '0x1.1193958000000p+5', '0x1.13f3200000000p+5', '0x1.165af68000000p+5', '0x1.18c6810000000p+5',
    '0x1.1b38138000000p+5', '0x1.1dafb68000000p+5', '0x1.202af10000000p+5', '0x1.22aec14000000p+5',
    '0x1.2536218000000p+5', '0x1.27c3984000000p+5', '0x1.2a547d0000000p+5', '0x1.2cee264000000p+5',
    '0x1.2f85a18000000p+5', '0x1.32311dc000000p+5', '0x1.34da5ac000000p+5', '0x1.3789af8000000p+5',
    '0x1.3a3f1e8000000p+5', '0x1.3cfdb00000000p+5', '0x1.3fbf640000000p+5', '0x1.4287340000000p+5',
    '0x1.45551fc000000p+5', '0x1.4829258000000p+5', '0x1.4b0690c000000p+5', '0x1.4de6d1c000000p+5',
    '0x1.50cd240000000p+5', '0x1.53bcfd4000000p+5', '0x1.56abe80000000p+5', '0x1.59a44d4000000p+5',
    '0x1.5ca2aa8000000p+5', '0x1.5fa33d8000000p+5', '0x1.62b12ac000000p+5', '0x1.65c1388000000p+5',
    '0x1.68d7158000000p+5', '0x1.6bf6b28000000p+5', '0x1.6ed316c000000p+5', '0x1.71b2d88000000p+5',
    '0x1.749a09c000000p+5', '0x1.7788be8000000p+5', '0x1.7a7ab94000000p+5', '0x1.7d743d0000000p+5',
    '0x1.80755cc000000p+5', '0x1.8379a58000000p+5', '0x1.8677c30000000p+5', '0x1.897d22c000000p+5',
    '0x1.8c89d48000000p+5', '0x1.8f99180000000p+5', '0x1.921d3bc000000p+5', '0x1.94a9894000000p+5',
    '0x1.9739290000000p+5', '0x1.99cc12c000000p+5', '0x1.9c623e4000000p+5', '0x1.9efba28000000p+5',
    '0x1.a19835c000000p+5', '0x1.a43d414000000p+5', '0x1.a6e0260000000p+5', '0x1.a98b900000000p+5',
    '0x1.ac3a224000000p+5', '0x1.aef169c000000p+5', '0x1.b463ce8000000p+5', '0x1.b9ee1fc000000p+5',
    '0x1.bd32440000000p+5', '0x1.c07ccbc000000p+5', '0x1.c60cc14000000p+5', '0x1.cbad5e4000000p+5',
    '0x1.ce817a4000000p+5', '0x1.d15e8dc000000p+5', '0x1.d465d18000000p+5', '0x1.d7773d4000000p+5',
    '0x1.da85714000000p+5', '0x1.dd9dd98000000p+5', '0x1.e0b9b28000000p+5', '0x1.e3d8ea8000000p+5',
    '0x1.e6fb6f8000000p+5', '0x1.ea286bc000000p+5', '0x1.ed93758000000p+5', '0x1.f10ac94000000p+5',
    '0x1.f47f900000000p+5', '0x1.f800bac000000p+5', '0x1.fc50f50000000p+5', '0x1.005629c000000p+6',
    '0x1.028975c000000p+6', '0x1.04be508000000p+6', '0x1.06f8b94000000p+6', '0x1.0938b9c000000p+6',
    '0x1.0b7e5b0000000p+6', '0x1.0dc9a60000000p+6', '0x1.0fee08c000000p+6', '0x1.1216ab4000000p+6',
    '0x1.14438c0000000p+6', '0x1.1674a94000000p+6', '0x1.18aa004000000p+6', '0x1.1ae8614000000p+6',
    '0x1.1d26364000000p+6', '0x1.1f6d358000000p+6', '0x1.22837c4000000p+6', '0x1.25aaeb8000000p+6',
    '0x1.28d424c000000p+6', '0x1.2c098cc000000p+6', '0x1.2f618cc000000p+6', '0x1.32c17f8000000p+6',
    '0x1.3629488000000p+6', '0x1.399eb64000000p+6', '0x1.3d1bfc4000000p+6', '0x1.40a0f6c000000p+6',
    '0x1.4433d44000000p+6', '0x1.47ce5c8000000p+6', '0x1.4a757e0000000p+6', '0x1.4d27b44000000p+6',
    '0x1.4fd7ac0000000p+6', '0x1.5292d40000000p+6', '0x1.55526d0000000p+6', '0x1.581666c000000p+6',
    '0x1.5db297c000000p+6', '0x1.60a1628000000p+6', '0x1.639540c000000p+6', '0x1.668e22c000000p+6',
    '0x1.6993d88000000p+6', '0x1.6c9eb20000000p+6', '0x1.6fae9cc000000p+6', '0x1.72c3854000000p+6',
    '0x1.75dd568000000p+6', '0x1.7b3d67c000000p+6', '0x1.80b3c5c000000p+6', '0x1.8637778000000p+6',
    '0x1.8bd1544000000p+6', '0x1.9181834000000p+6', '0x1.9748284000000p+6', '0x1.9d25620000000p+6',
    '0x1.a3194a0000000p+6', '0x1.a6ba6e8000000p+6', '0x1.aa60d94000000p+6', '0x1.adeaf4c000000p+6',
    '0x1.b178e7c000000p+6', '0x1.b89f950000000p+6', '0x1.bc43cf4000000p+6', '0x1.bff7930000000p+6',
    '0x1.c75d468000000p+6', '0x1.cee8ba4000000p+6', '0x1.d69a8d8000000p+6', '0x1.de6591c000000p+6',
    '0x1.e648fe0000000p+6', '0x1.ee6164c000000p+6', '0x1.f69244c000000p+6', '0x1.feea514000000p+6',
    '0x1.03acd90000000p+7', '0x1.07f7fb0000000p+7', '0x1.0c56b40000000p+7', '0x1.10c9248000000p+7',
    '0x1.154f678000000p+7', '0x1.19e9914000000p+7', '0x1.1e97af8000000p+7', '0x1.234f8cc000000p+7',
    '0x1.2825468000000p+7', '0x1.2d0eeb0000000p+7', '0x1.320c65c000000p+7', '0x1.371d984000000p+7',
    '0x1.3c4e67c000000p+7', '0x1.416dfb0000000p+7', '0x1.46abdfc000000p+7', '0x1.4abdf78000000p+7',
    '0x1.4edcd60000000p+7', '0x1.5740ce8000000p+7', '0x1.5b85d30000000p+7', '0x1.5fe6600000000p+7',
    '0x1.68bf8b0000000p+7', '0x1.6ebac2c000000p+7', '0x1.74c8170000000p+7', '0x1.7af8188000000p+7',
    '0x1.8139c6c000000p+7', '0x1.879ebcc000000p+7', '0x1.8e14bbc000000p+7', '0x1.94ae790000000p+7',
    '0x1.9b6cc78000000p+7', '0x1.a23b660000000p+7', '0x1.a92eda4000000p+7', '0x1.b03165c000000p+7',
    '0x1.b758d44000000p+7', '0x1.bea5db4000000p+7', '0x1.c6192f0000000p+7', '0x1.cd99d28000000p+7',
    '0x1.d540704000000p+7', '0x1.e4e5a24000000p+7', '0x1.ed00c5c000000p+7', '0x1.f525e24000000p+7',
    '0x1.02f2638000000p+8', '0x1.0b8f9d0000000p+8', '0x1.141ec28000000p+8', '0x1.1cdcc34000000p+8',
    '0x1.25ee908000000p+8', '0x1.2f56748000000p+8', '0x1.312b31c000000p+8', '0x1.3b51e30000000p+8',
    '0x1.45de86c000000p+8', '0x1.50d3fac000000p+8', '0x1.5c17ab8000000p+8', '0x1.67c52f0000000p+8',
    '0x1.73bcc60000000p+8', '0x1.801c578000000p+8', '0x1.8d09f50000000p+8', '0x1.9a3b8c8000000p+8',
    '0x1.a7fe918000000p+8', '0x1.b62b1b4000000p+8', '0x1.c4be2c0000000p+8', '0x1.d3e84e8000000p+8',
    '0x1.e376354000000p+8', '0x1.f39d748000000p+8', '0x1.0230ef0000000p+9', '0x1.0ae36d4000000p+9',
    '0x1.13c2f58000000p+9', '0x1.1cf055c000000p+9', '0x1.266bc44000000p+9', '0x1.3034f60000000p+9',
    '0x1.3a7ab14000000p+9', '0x1.4fc3478000000p+9', '0x1.66ad254000000p+9', '0x1.7f008dc000000p+9',
    '0x1.98f7ea0000000p+9', '0x1.b4e7fb0000000p+9', '0x1.d277e6c000000p+9', '0x1.f271378000000p+9',
    '0x1.0a381ac000000p+10', '0x1.1c2d168000000p+10', '0x1.2f56748000000p+10', '0x1.4414294000000p+10',
    '0x1.5a0cd98000000p+10', '0x1.71aa9b8000000p+10', '0x1.8a62548000000p+10', '0x1.a54d68c000000p+10',
    '0x1.d277e6c000000p+10', '0x1.0230ef0000000p+11', '0x1.1e0372c000000p+11', '0x1.3bfa0ec000000p+11',
    '0x1.5e28b24000000p+11', '0x1.840aaac000000p+11', '0x1.ad7ba68000000p+11', '0x1.d9f7160000000p+11',
    '0x1.0645f1c000000p+12', '0x1.2308000000000p+12', '0x1.421cbd0000000p+12', '0x1.64bf7bc000000p+12',
    '0x1.8af8924000000p+12', '0x1.b48c000000000p+12', '0x1.e4580f0000000p+12', '0x1.0b8f9d0000000p+13',
    '0x1.283a6dc000000p+13', '0x1.487d9fc000000p+13', '0x1.6c96ae8000000p+13', '0x1.8fbacb8000000p+13',
    '0x1.ba5e148000000p+13', '0x1.ef30000000000p+13', '0x1.0ff27e0000000p+14', '0x1.2d9d3c8000000p+14',
    '0x1.4bc68f4000000p+14', '0x1.70a3bbc000000p+14', '0x1.949abb4000000p+14', '0x1.c0586ec000000p+14',
    '0x1.f6b0ba4000000p+14', '0x1.147accc000000p+15', '0x1.33331c8000000p+15', '0x1.5999800000000p+15',
    '0x1.79048bc000000p+15'
]

UHEX = [
    '0x1.41f0271a89386p-10', '0x1.4162fe81caf1dp-10', '0x1.41455e9ddf139p-10', '0x1.410b346a39811p-10',
    '0x1.40d4f6cde71e0p-10', '0x1.40a0fb335e6d9p-10', '0x1.406f86ed6cbfdp-10', '0x1.40532c990db84p-10',
    '0x1.4037bbfaa81aap-10', '0x1.402554c402fa1p-10', '0x1.40086c347eb3fp-10', '0x1.3fec91cf71bd2p-10',
    '0x1.3fd916832ef9cp-10', '0x1.3fbc566980e09p-10', '0x1.3fa3d53bd12a9p-10', '0x1.3f929ab8e268fp-10',
    '0x1.3f7be96d77251p-10', '0x1.3f6bf5e34f666p-10', '0x1.3f572b3512d44p-10', '0x1.3f426fa191ff7p-10',
    '0x1.3f2f6d6d0466ep-10', '0x1.3f19bfd3c6465p-10', '0x1.3f07763c94ca8p-10', '0x1.3ef47eb6877b2p-10',
    '0x1.3ee4f52163bc5p-10', '0x1.3ed40ccbec343p-10', '0x1.3ec4426d91accp-10', '0x1.3eb72389558ebp-10',
    '0x1.3e9d3a13a8b3dp-10', '0x1.3e93dec0ddc6ep-10', '0x1.3e8c9e4f9a148p-10', '0x1.3e834326a7037p-10',
    '0x1.3e79b8377aaeep-10', '0x1.3e6f7bef56378p-10', '0x1.3e5b03a257660p-10', '0x1.3e37b019374d6p-10',
    '0x1.3e17238695ad7p-10', '0x1.3e0386d853fbdp-10', '0x1.3df38ba41b611p-10', '0x1.3df02e2890ca8p-10',
    '0x1.3dec40f6e9535p-10', '0x1.3de9d30e24799p-10', '0x1.3df1c96313752p-10', '0x1.3df1cc4744588p-10',
    '0x1.3dee931ea6fd7p-10', '0x1.3de9a7bbc79fdp-10', '0x1.3de3bc7501e13p-10', '0x1.3de78895ff564p-10',
    '0x1.3deb8582209a8p-10', '0x1.3dee150203500p-10', '0x1.3dee95c7ba3d2p-10', '0x1.3def4496400a0p-10',
    '0x1.3df146ac5559fp-10', '0x1.3df4041c14c82p-10', '0x1.3df5b48f1a423p-10', '0x1.3df8ffa001d8ep-10',
    '0x1.3dfe06e70f534p-10', '0x1.3e0660fdd26d3p-10', '0x1.3e0a926fe2ccfp-10', '0x1.3e097fbc2c2e9p-10',
    '0x1.3e04576c09de5p-10', '0x1.3dfae85b0f20ep-10', '0x1.3e071f30c2108p-10', '0x1.3e10deddc772bp-10',
    '0x1.3e2c5116e1187p-10', '0x1.3e3e3e730a089p-10', '0x1.3e4a1d900554bp-10', '0x1.3e51988587ed5p-10',
    '0x1.3e589cbcb341dp-10', '0x1.3e5fc87defbcfp-10', '0x1.3e6221463c463p-10', '0x1.3e5e932bac772p-10',
    '0x1.3e545ca77d49cp-10', '0x1.3e4392934d08ap-10', '0x1.3e38a60d7d580p-10', '0x1.3e441d8a3625ap-10',
    '0x1.3e5f5f58b5c20p-10', '0x1.3e790d0c99c35p-10', '0x1.3e89cab3d8287p-10', '0x1.3e938965ce54bp-10',
    '0x1.3e97d8a5cc6fcp-10', '0x1.3e849e49fab6fp-10', '0x1.3e843e7182d55p-10', '0x1.3e97b265eddfep-10',
    '0x1.3ead1140e48d6p-10', '0x1.3ebc80372807cp-10', '0x1.3ec6e8030cce0p-10', '0x1.3ee02595800fdp-10',
    '0x1.3eff66c83aef8p-10', '0x1.3f14311d3d743p-10', '0x1.3f2718b4680c8p-10', '0x1.3f3ee787bf0a1p-10',
    '0x1.3f4bd2261db3dp-10', '0x1.3f4f51dcff393p-10', '0x1.3f4e0e3af0b4ap-10', '0x1.3f4964ce5ab9fp-10',
    '0x1.3f45b8ccd2affp-10', '0x1.3f748d9fe0e6ep-10', '0x1.3fa4e021b7ebap-10', '0x1.3fcd93ab242cap-10',
    '0x1.3ff3df7199b22p-10', '0x1.40090bdc0f170p-10', '0x1.400eba11bb9a5p-10', '0x1.40074cb38946ep-10',
    '0x1.3ff569ca1e74ep-10', '0x1.3fee6d7eac8f9p-10', '0x1.3fed3f0e24765p-10', '0x1.3ff0da28ce3e9p-10',
    '0x1.40022906aa623p-10', '0x1.400641cd2133cp-10', '0x1.40178fb129e6dp-10', '0x1.40168cb8dc72dp-10',
    '0x1.4007aaa60cb15p-10', '0x1.3fe07ba69afcbp-10', '0x1.400f2030eaa02p-10', '0x1.40264dfa9db8bp-10',
    '0x1.40172e6abef8ep-10', '0x1.3ffd7893b1421p-10', '0x1.3feabe97206d1p-10', '0x1.3ff8bddf7897ep-10',
    '0x1.3ff018a5e9684p-10', '0x1.3fd90e25585dfp-10', '0x1.3fd56f66d3c5fp-10', '0x1.3fcbd7a58d4b5p-10',
    '0x1.3fb3307f71cf9p-10', '0x1.3f87c6ecfa36fp-10', '0x1.3f506a0e4fa29p-10', '0x1.3f30fd82d0669p-10',
    '0x1.3ef42be9a55e4p-10', '0x1.3ece08bddc508p-10', '0x1.3eb630fb71b43p-10', '0x1.3e67d875c4937p-10',
    '0x1.3e25a414ffdb5p-10', '0x1.3dcc11f96bb41p-10', '0x1.3d8e23976763ap-10', '0x1.3d570a95dbc8dp-10',
    '0x1.3cdbff1e05b19p-10', '0x1.3c700e7f3b482p-10', '0x1.3c05ad3b9b255p-10', '0x1.3bcf4b375c819p-10',
    '0x1.3b686d29a546dp-10', '0x1.3ace2c9357fb9p-10', '0x1.3a62aad3803a3p-10', '0x1.3a0897475f378p-10',
    '0x1.398d0d8f3fd97p-10', '0x1.397c875e19600p-10', '0x1.39b72c875cf8ap-10', '0x1.39b80735c53d9p-10',
    '0x1.39d7f1f56e668p-10', '0x1.39fea3d00c6fap-10', '0x1.3a30450fc4415p-10', '0x1.3a68a90e541efp-10',
    '0x1.3ab19c365d96ap-10', '0x1.3afc8735f271ep-10', '0x1.3b5124ae4ffc2p-10', '0x1.3baad094b0523p-10',
    '0x1.3bff7953b05f3p-10', '0x1.3c4b2fd0f4fa8p-10', '0x1.3c93887be9f72p-10', '0x1.3ce563785d98ap-10',
    '0x1.3cf918b769b99p-10', '0x1.3d01c9359a771p-10', '0x1.3d34596a539bcp-10', '0x1.3d9fa899099bap-10',
    '0x1.3db8833251411p-10', '0x1.3de0a45ede80dp-10', '0x1.3e08db2315de7p-10', '0x1.3e0b7bdea0c5ap-10',
    '0x1.3e141d7382bd0p-10', '0x1.3e2b1551f134fp-10', '0x1.3e4b16c37576dp-10', '0x1.3e6b7db4f7ce0p-10',
    '0x1.3e95b8ba89c66p-10', '0x1.3ea8a6b4394ccp-10', '0x1.3ef0ee3a28d9fp-10', '0x1.3f38b844811f1p-10',
    '0x1.3ee7e2db7e27fp-10', '0x1.3eedea357542bp-10', '0x1.3ef3d8e2d0c60p-10', '0x1.3efe20816f516p-10',
    '0x1.3f02412b3b13fp-10', '0x1.3f07f2e3d79bap-10', '0x1.3f23d8256e5dcp-10', '0x1.403d4270eea12p-10',
    '0x1.411f73151c123p-10', '0x1.4078f08231c27p-10', '0x1.3f771a1d3f878p-10', '0x1.3f716fea2dd0ep-10',
    '0x1.3f7a00c43b8dfp-10', '0x1.3f7bcb3c36c14p-10', '0x1.3f8582e1ab1fdp-10', '0x1.3f8c1d9b5c21bp-10',
    '0x1.3fa6dea32efdfp-10', '0x1.3fefcdd4ef78dp-10', '0x1.3fb8eda4b0faap-10', '0x1.3fb56dc76a898p-10',
    '0x1.3fc5ede2e143dp-10', '0x1.3fd186771f038p-10', '0x1.3fd7b6bfbb6fep-10', '0x1.407972b25a094p-10',
    '0x1.419c4c1cd06e8p-10', '0x1.418f1b3064aa7p-10', '0x1.416e8bca252cep-10', '0x1.408051ba2aaa8p-10',
    '0x1.401fa98f16021p-10', '0x1.403ab91a72aa0p-10', '0x1.40156746507d9p-10', '0x1.3ff07ad552918p-10',
    '0x1.3fd19159d0aecp-10', '0x1.3fcdee68cbec9p-10', '0x1.3fbb31f9323dbp-10', '0x1.3fa81607d2cc7p-10',
    '0x1.3f90efa5de517p-10', '0x1.3f774cd114175p-10', '0x1.3f6f4bb5b4580p-10', '0x1.3f7318abc2299p-10',
    '0x1.3f80438427056p-10', '0x1.3f84f151285f3p-10', '0x1.3f1e0ca19b41cp-10', '0x1.3f38953941daap-10',
    '0x1.3f1f3d04c8b55p-10', '0x1.3ec1273459c24p-10', '0x1.3e90173cb30e2p-10', '0x1.3e73614861c35p-10',
    '0x1.3e4f741d59e38p-10', '0x1.3e3f4297ca2fep-10', '0x1.3e348640055bap-10', '0x1.3e291c21e0818p-10',
    '0x1.3e0dbb82e74c0p-10', '0x1.3e081233f96a6p-10', '0x1.3de3cea682f3cp-10', '0x1.3d81e62fa03e2p-10',
    '0x1.3d211d18cd23ep-10', '0x1.3ce081ea40df5p-10', '0x1.3cbd83c8390b0p-10', '0x1.3c99f767017ccp-10',
    '0x1.3c4aebba72f53p-10', '0x1.3bf467d603069p-10', '0x1.3bf83f8680967p-10', '0x1.3b8a5d026ec89p-10',
    '0x1.3b12894776008p-10', '0x1.3aa7c64a620fap-10', '0x1.3a6976c528fccp-10', '0x1.3a2a6429691c5p-10',
    '0x1.3a10671215073p-10', '0x1.39fd034e6442dp-10', '0x1.39ea4eb0a8b33p-10', '0x1.39b4acd297a40p-10',
    '0x1.39c2389dbe910p-10', '0x1.39489ed832174p-10', '0x1.391dac90578c4p-10', '0x1.38f30eaabe74ep-10',
    '0x1.38c784984248ep-10', '0x1.389a94f55b01cp-10', '0x1.3888537516245p-10', '0x1.383ae5f9327c5p-10',
    '0x1.37a8cdd6ea6c1p-10', '0x1.37637deeb6e6ep-10', '0x1.3725a283d8828p-10', '0x1.369f282ff1d16p-10',
    '0x1.3652d9da9d2d6p-10', '0x1.36371afbf76b4p-10', '0x1.3613ec1bb1537p-10', '0x1.35f90c81a95e4p-10',
    '0x1.35c6ce820ada8p-10', '0x1.358dddb8f3c1ep-10', '0x1.3541b3b0aefb2p-10', '0x1.34f4daad0f1b3p-10',
    '0x1.34c575e2f0280p-10', '0x1.34960083e0ebap-10', '0x1.34771948d535cp-10', '0x1.345795004a699p-10',
    '0x1.342c521cfdd76p-10', '0x1.33f4ef1a2d7a2p-10', '0x1.33b51426c4073p-10', '0x1.337a9af865863p-10',
    '0x1.333733448fca9p-10', '0x1.32f25c9c23bb6p-10', '0x1.32aeb40b434a3p-10', '0x1.326bf29e54482p-10',
    '0x1.3225791642698p-10', '0x1.31dd5a7be1e1dp-10', '0x1.3172e4d5688aep-10', '0x1.310f48809884fp-10',
    '0x1.30b4e3b35575bp-10', '0x1.305c16e125874p-10', '0x1.3025f90fabdc4p-10', '0x1.2ff0505749c05p-10',
    '0x1.2fd58dc880168p-10', '0x1.2f848b805e299p-10', '0x1.2f4e76b85fbe3p-10', '0x1.2f37e1a85b824p-10',
    '0x1.2ee3af719de96p-10', '0x1.2ed269f7692b0p-10', '0x1.2e170046afbbap-10', '0x1.2daddc0f5c7bbp-10',
    '0x1.2d44932a6346ep-10', '0x1.2d0d8f66dd2afp-10', '0x1.2cd8bc3412b7cp-10', '0x1.2ca199091a4acp-10',
    '0x1.2c6aadfa3888ep-10', '0x1.2c35e7b94cd01p-10', '0x1.2bfac446a16f3p-10', '0x1.2bc165915c881p-10',
    '0x1.2b98c992e2244p-10', '0x1.2b802f649e203p-10', '0x1.2aec9f3e512e4p-10', '0x1.2abb2570fb299p-10',
    '0x1.2a6a1f3128368p-10', '0x1.2a1a84ec3b8f2p-10', '0x1.29f4709baf0a2p-10', '0x1.29a8dbaa96b06p-10',
    '0x1.295d755ac440dp-10', '0x1.28f73fa26fff4p-10', '0x1.2886c32bc1a4ap-10', '0x1.28531fe45e50ap-10',
    '0x1.27e943cdd23bdp-10', '0x1.27b3db36707ecp-10', '0x1.277d71f80ea53p-10', '0x1.2748b1e4433cdp-10',
    '0x1.2717274fa4e99p-10', '0x1.26e697cb6ed41p-10', '0x1.26c984d701dd2p-10', '0x1.2650b22f5659bp-10',
    '0x1.2639ecb525146p-10', '0x1.25dcd7fece6bfp-10', '0x1.257ed7d91cc48p-10', '0x1.25206997d7041p-10',
    '0x1.24f4397a7a92dp-10', '0x1.24a2b7c9d816cp-10', '0x1.246a2ce692579p-10', '0x1.2438fda3873cbp-10',
    '0x1.240b9d05fc1dfp-10', '0x1.23abc55563872p-10', '0x1.237b8f74b6c01p-10', '0x1.2329907dd086dp-10',
    '0x1.2306df49d82dep-10', '0x1.22c0ef997c907p-10', '0x1.228134f3bb340p-10', '0x1.22341fc085731p-10',
    '0x1.21fb1d0bc5c38p-10', '0x1.21c20b07989e3p-10', '0x1.2190367f111ccp-10', '0x1.215e59795d504p-10',
    '0x1.212d0ea6b0bb9p-10', '0x1.20fb7ce664918p-10', '0x1.20c97e6efe7d0p-10', '0x1.209b62de79983p-10',
    '0x1.2042b0a19f42cp-10', '0x1.1fde6b8727098p-10', '0x1.1f778e2b2eb64p-10', '0x1.1efa43d99ff8bp-10',
    '0x1.1e9ca8a6ce1a6p-10', '0x1.1e59650fcd89cp-10', '0x1.1e22b32288014p-10', '0x1.1dd17562daf87p-10',
    '0x1.1d8199dc39752p-10', '0x1.1d30011c4815bp-10', '0x1.1cde86d7801a1p-10', '0x1.1c7e1bc39e940p-10',
    '0x1.1bfd3cb3d6ffep-10', '0x1.1b86fe398d603p-10', '0x1.1b00ed66492f0p-10', '0x1.1aa376bce33c2p-10',
    '0x1.1a485654984c3p-10', '0x1.19ea1a5cf8537p-10', '0x1.198b5ce014a4bp-10', '0x1.1921afc36b070p-10',
    '0x1.18ba369b0e37bp-10', '0x1.18776075b0f3dp-10', '0x1.17efab1053cc2p-10', '0x1.1764dbdb03482p-10',
    '0x1.16d74f0d0dd20p-10', '0x1.164cc3ef6f895p-10', '0x1.15b94ee9c9b08p-10', '0x1.151ce7d3356e8p-10',
    '0x1.14847b07b861ep-10', '0x1.1427135aa7d05p-10', '0x1.13c8cdbd54f06p-10', '0x1.135ad3cad2365p-10',
    '0x1.12ed2db3cade6p-10', '0x1.127ed64436e2dp-10', '0x1.1213411562cffp-10', '0x1.1181bc0b649edp-10',
    '0x1.10dadd83ec0d2p-10', '0x1.10362e5cdcf65p-10', '0x1.0f8ff08fc0812p-10', '0x1.0ed7b8d1165d2p-10',
    '0x1.0e81a50aab004p-10', '0x1.0dd8d248c8344p-10', '0x1.0d54971c801a9p-10', '0x1.0ccd539b2d4d3p-10',
    '0x1.0c1ff93de6c27p-10', '0x1.0bc8ba02558b2p-10', '0x1.0b71bcb3f84e3p-10', '0x1.0b24b8e5fdd54p-10',
    '0x1.0ac3afded8055p-10', '0x1.0a6bca0302cb6p-10', '0x1.0a13d324a26e4p-10', '0x1.09616f821c2d7p-10',
    '0x1.08ada85c5a0b1p-10', '0x1.07fad413d937cp-10', '0x1.0745d1fb9a240p-10', '0x1.066dd44c3248ap-10',
    '0x1.05ea0c8176a5bp-10', '0x1.05655998aa352p-10', '0x1.04dfdb188973bp-10', '0x1.045975541f8d2p-10',
    '0x1.03989d0a6feb7p-10', '0x1.033934357092cp-10', '0x1.027ec91df14cap-10', '0x1.0222940e1d2f3p-10',
    '0x1.01609e54c93a7p-10', '0x1.00dfa39710d16p-10', '0x1.0066a848a94b4p-10', '0x1.fed88280c3121p-11',
    '0x1.fe4a12e4d2c2ep-11', '0x1.fcb611394a498p-11', '0x1.fb29ad118f022p-11', '0x1.f9ad8b1933128p-11',
    '0x1.f81e5b414398fp-11', '0x1.f684f9f3a0e63p-11', '0x1.f4f26b50aa95cp-11', '0x1.f36024239730ap-11',
    '0x1.f1b92252c49c1p-11', '0x1.f02107e5669abp-11', '0x1.ee408b35a220fp-11', '0x1.ed184837c470dp-11',
    '0x1.ebf00658a2f9ap-11', '0x1.eacac060ed3c3p-11', '0x1.e9ad50d823cf8p-11', '0x1.e80e0a0f0dbd3p-11',
    '0x1.e66bcbc5c8165p-11', '0x1.e4ba2b0c36f59p-11', '0x1.e302b08289995p-11', '0x1.e1e4abc390962p-11',
    '0x1.e0d0f2611914dp-11', '0x1.dfbbf36b016bdp-11', '0x1.de04f6c52ddedp-11', '0x1.dd63df4a3bf2bp-11',
    '0x1.dc209efbc42b9p-11', '0x1.db424be9ccffap-11', '0x1.da63ae89b8db1p-11', '0x1.d8a45e57ff5d3p-11',
    '0x1.d6efb478288f4p-11', '0x1.d530d595b1e58p-11', '0x1.d366eced13d11p-11', '0x1.d199db3551c06p-11',
    '0x1.cfc86b485db44p-11', '0x1.cdf9a334a207fp-11', '0x1.cc76f773fb4dcp-11', '0x1.caf120b088f28p-11',
    '0x1.c9dc42a90d0fep-11', '0x1.c8c645b3b6fa8p-11', '0x1.c7b966648dcd9p-11', '0x1.c5b5ae5939c54p-11',
    '0x1.c3dc889588c23p-11', '0x1.c2e83c3d48e68p-11', '0x1.c10f7ed9ceddcp-11', '0x1.c0219cd909599p-11',
    '0x1.bdddd2b03b69bp-11', '0x1.bc871789f0f21p-11', '0x1.bb3393d0a2a9ap-11', '0x1.b9e488600e756p-11',
    '0x1.b8b62d97a626bp-11', '0x1.b78060873f050p-11', '0x1.b59841debc996p-11', '0x1.b3b7a191f5ed1p-11',
    '0x1.b1d2a45855670p-11', '0x1.afd6fcce2b9ebp-11', '0x1.adc54787414d6p-11', '0x1.acbd21f99b5dfp-11',
    '0x1.aab09818464b9p-11', '0x1.a9a994c0a34dap-11', '0x1.a7a93b94ea2a2p-11', '0x1.a5529d9337ef9p-11',
    '0x1.a366b5ceffd02p-11', '0x1.a179e4e6d65cap-11', '0x1.9f9111061f21dp-11', '0x1.9d89d4f6e8542p-11',
    '0x1.9b7a73e8c6a95p-11', '0x1.99652b6cf4dd0p-11', '0x1.985401fa9cf2fp-11', '0x1.962f81cfa2f11p-11',
    '0x1.940a96037519dp-11', '0x1.91e14248993c4p-11', '0x1.8fb735e7f1815p-11', '0x1.8d8b9fdec0f8fp-11',
    '0x1.8c74dc96073d4p-11', '0x1.8a4457fb84096p-11', '0x1.880f513b44d6ep-11', '0x1.85d7a7c1ee37dp-11',
    '0x1.837c75d4ba97ep-11', '0x1.81460f643a6e4p-11', '0x1.7f13983efad16p-11', '0x1.7cdd8dc54f84dp-11',
    '0x1.7a94467da56e8p-11', '0x1.784c89d3516abp-11', '0x1.7607709cd0ec3p-11', '0x1.73b3124d95e6dp-11',
    '0x1.721375f5601cep-11', '0x1.707329adf8237p-11', '0x1.6eefb0ad276f0p-11', '0x1.6d6711cef30e6p-11',
    '0x1.6bdf06ddb3ecdp-11', '0x1.6a56499a1f01cp-11', '0x1.67fa8ece2f5b1p-11', '0x1.659832e01e71cp-11',
    '0x1.6332e075160d2p-11', '0x1.60c8f9e5abeddp-11', '0x1.5ee5225120f51p-11', '0x1.5d01e731c3559p-11',
    '0x1.5b1dcc5d1f37bp-11', '0x1.59387f345d1ecp-11', '0x1.571a14427b44ep-11', '0x1.54a9edd3a8f3fp-11',
    '0x1.523d6e0720f81p-11', '0x1.4fd27836b7baep-11', '0x1.4d66f3b54342fp-11', '0x1.4cd8c7b48e745p-11',
    '0x1.4a8f3c005bbeep-11', '0x1.484949efe32e2p-11', '0x1.4604b303c34a2p-11', '0x1.43c08aca40c0fp-11',
    '0x1.420762f919af9p-11', '0x1.404ecb7cca181p-11', '0x1.3ec62d57fc420p-11', '0x1.3d3e52369612dp-11',
    '0x1.3bb81c7098feep-11', '0x1.3a34b3c734d57p-11', '0x1.37d6fd4d0d3c6p-11', '0x1.357c512844910p-11',
    '0x1.332422ec19f6fp-11', '0x1.30d30c7244284p-11', '0x1.2ec59cd3b40b8p-11', '0x1.2cb9265e4f320p-11',
    '0x1.2ab1175e58d5ap-11', '0x1.28a635c69aef8p-11', '0x1.2689c74e69ea1p-11', '0x1.244984511e0c8p-11',
    '0x1.232900264926bp-11', '0x1.20f16da3265aap-11', '0x1.1ebdfe596f688p-11', '0x1.1c8f607883720p-11',
    '0x1.1a6734bb4c1e6p-11', '0x1.18446a975cce6p-11', '0x1.162a0c12b43ddp-11', '0x1.15069a12e7077p-11',
    '0x1.13e63d5ed8e98p-11', '0x1.11d458115417dp-11', '0x1.1083e2da9fb7fp-11', '0x1.0f368b2f1d9f9p-11',
    '0x1.0deb9c83f9e3fp-11', '0x1.0bedad7df3945p-11', '0x1.09f2b328b8db0p-11', '0x1.07fa1670a19bep-11',
    '0x1.06052cf24286bp-11', '0x1.0452fb075dcafp-11', '0x1.02a65ccd78bacp-11', '0x1.00fcb5f73429cp-11',
    '0x1.feaa2a7ea8ca8p-12', '0x1.fcf0bde2abeb0p-12', '0x1.f94ad9c0fd6d3p-12', '0x1.f5a26750e2998p-12',
    '0x1.f215cdc6ebbe4p-12', '0x1.ee8ab95dd107dp-12', '0x1.ecc5bce6cf161p-12', '0x1.e93fadda9703ap-12',
    '0x1.e77ec582041fcp-12', '0x1.e40d68042214cp-12', '0x1.e0afc7ccceb31p-12', '0x1.dda03c52a482ap-12',
    '0x1.db0b3af9bb13cp-12', '0x1.d88576294b3a7p-12', '0x1.d5fc7bb116eb5p-12', '0x1.d37320f337d2ep-12',
    '0x1.d033ef62934a4p-12', '0x1.ce96e2eab005bp-12', '0x1.cb6b0134a4063p-12', '0x1.c9d8822f824eap-12',
    '0x1.c6b6a03c1a4e0p-12', '0x1.c4c10d319170fp-12', '0x1.c2cd3b337cf50p-12', '0x1.c0cdb4855a292p-12',
    '0x1.bed4b9b89fbf7p-12', '0x1.bcaeca08d6d21p-12', '0x1.ba82b8d17e0c1p-12', '0x1.b780ee1e5eddbp-12',
    '0x1.b47a66f90e3f0p-12', '0x1.b170f0b8bf7f5p-12', '0x1.ae6976526b452p-12', '0x1.ace9a161117a9p-12',
    '0x1.a9f8a066b44c4p-12', '0x1.a88ebee74afb0p-12', '0x1.a5a35bb7b733ep-12', '0x1.a2c6e9fd4127fp-12',
    '0x1.a1ffdf5f96654p-12', '0x1.9f577669c5b17p-12', '0x1.9cb0b24041f16p-12', '0x1.9a0cd4c8fdb98p-12',
    '0x1.976ab8b7aeb7cp-12', '0x1.94c54e5d85ef6p-12', '0x1.921fac5ade735p-12', '0x1.8f23c1d4e4bb7p-12',
    '0x1.8c2ff9f543464p-12', '0x1.89b15d408280cp-12', '0x1.8734d6fb18422p-12', '0x1.84b79e3b91806p-12',
    '0x1.82ef42a9a2703p-12', '0x1.8126fe5229082p-12', '0x1.7e67c5bd5e543p-12', '0x1.7babef389438ep-12',
    '0x1.78f71a5fa2cdap-12', '0x1.764c33eb4a7e1p-12', '0x1.73ff4609ed0ffp-12', '0x1.71b6c48c0c26dp-12',
    '0x1.6f8584a369f22p-12', '0x1.6d51a6b193f79p-12', '0x1.6b692f2210948p-12', '0x1.68be28f0ace5bp-12',
    '0x1.6763e8a16d169p-12', '0x1.64bd9dc496b74p-12', '0x1.636b94f9ea0d4p-12', '0x1.60d2b984f25b1p-12',
    '0x1.5e6c942e69eddp-12', '0x1.5c041b6e5b3c6p-12', '0x1.599d0ae57e333p-12', '0x1.57402a679e251p-12',
    '0x1.566e3c046aa13p-12', '0x1.53e4362658d77p-12', '0x1.52a02d9a35852p-12', '0x1.515bc27d92d07p-12',
    '0x1.5018925b67168p-12', '0x1.4d90f3b5920aep-12', '0x1.4bbf1f0ebe24ap-12', '0x1.495a16ec48c6bp-12',
    '0x1.46fab3e079fb1p-12', '0x1.449ed478e35cbp-12', '0x1.424275d8c5afep-12', '0x1.4130937836733p-12',
    '0x1.3fac5c0c0145cp-12', '0x1.3e293b5abd2b4p-12', '0x1.3c3665d4fd705p-12', '0x1.3a4e4d0ed99e7p-12',
    '0x1.3865d85f319eap-12', '0x1.375cbec985c5ep-12', '0x1.3653383cd20b9p-12', '0x1.3512e75cc1cf6p-12',
    '0x1.3371e2fd52bb0p-12', '0x1.31dfc9eeff658p-12', '0x1.3039d1d7703c2p-12', '0x1.2e881349b17adp-12',
    '0x1.2d51609d2e183p-12', '0x1.2c18e3ba29268p-12', '0x1.2ae03a21563a7p-12', '0x1.29a70e62d370ep-12',
    '0x1.286ed6d7d6d9dp-12', '0x1.2739bbf2210f1p-12', '0x1.25fb6ded46b74p-12', '0x1.24aedc09c91c0p-12',
    '0x1.2321c9e9db7a4p-12', '0x1.21833918b9198p-12', '0x1.1ff48c9273650p-12', '0x1.1e6702ab24126p-12',
    '0x1.1d6ce4fd7a34ep-12', '0x1.1c73dfb578000p-12', '0x1.1a7e986557515p-12', '0x1.19819e7603bedp-12',
    '0x1.1882d9645e2eap-12', '0x1.1781c7ae7c41dp-12', '0x1.168754bbc8686p-12', '0x1.158c749ecb8d4p-12',
    '0x1.1490cb4adda87p-12', '0x1.1394a87bfc68ap-12', '0x1.127bbeba4f524p-12', '0x1.1161f9fb6e420p-12',
    '0x1.102b6e4848509p-12', '0x1.0ee05143c3df1p-12', '0x1.0d9394d66151ep-12', '0x1.0c46ae37b7f14p-12',
    '0x1.0af8dacaf1429p-12', '0x1.09ac73294ff60p-12', '0x1.0905700255628p-12', '0x1.07c082abfc100p-12',
    '0x1.0677c3978a066p-12', '0x1.0544de3de8495p-12', '0x1.04a9a66a8b02dp-12', '0x1.04102263b7792p-12',
    '0x1.032f751f8c689p-12', '0x1.02515c88987f2p-12', '0x1.0177ff5237d92p-12', '0x1.ff8b4c0b2da7cp-13',
    '0x1.fd020cd8ed596p-13', '0x1.fa7956a3b55adp-13', '0x1.f7300aa214c36p-13', '0x1.f20494e53944ep-13',
    '0x1.ece9216582815p-13', '0x1.ea5f51701b98fp-13', '0x1.e7ddbfb52a64cp-13', '0x1.e56576031bdf8p-13',
    '0x1.e2e8ebef08b94p-13', '0x1.dfe59fe1c5195p-13', '0x1.dcdd52b58d2bap-13', '0x1.d7dcf633e67fcp-13',
    '0x1.d4e1d721753b4p-13', '0x1.d22209cc5bb2cp-13', '0x1.cf45dece550eap-13', '0x1.cc2b2ef49e171p-13',
    '0x1.c9006fe376591p-13', '0x1.c2f8ddc3eeb40p-13', '0x1.bf73b4d153f59p-13', '0x1.bdaf1722e0da2p-13',
    '0x1.bbec31e20d978p-13', '0x1.b7b9ef684969bp-13', '0x1.b383f0a155d11p-13', '0x1.af67cce10f56ep-13',
    '0x1.ab5c58ef2c453p-13', '0x1.a93284f0e4890p-13', '0x1.a4c0279809eefp-13', '0x1.a038e091cb5cep-13',
    '0x1.9b9bcc4c19fb8p-13', '0x1.970f149f1b298p-13', '0x1.9346068e126cap-13', '0x1.8f870e3987d36p-13',
    '0x1.8a7cc8301a6dbp-13', '0x1.857e75ad41f22p-13', '0x1.8139d92cc073ep-13', '0x1.7cfc0832019d4p-13',
    '0x1.78ca3f067a070p-13', '0x1.74919043e6ccdp-13', '0x1.6ff5a62f52cb5p-13', '0x1.6c0a6021f1a78p-13',
    '0x1.684b017be7205p-13', '0x1.6446f91267b22p-13', '0x1.61a40e4fba5cfp-13', '0x1.5f0f1f97b61afp-13',
    '0x1.59ec66ed57c84p-13', '0x1.549a1219306e8p-13', '0x1.50caa891b8234p-13', '0x1.4d0365672ad9fp-13',
    '0x1.4956332acb1e0p-13', '0x1.459796425ca8cp-13', '0x1.4149ba19bda97p-13', '0x1.3d1a60a79fe93p-13',
    '0x1.3a1168820e36bp-13', '0x1.370e3e0b29e0dp-13', '0x1.3381663491f7ap-13', '0x1.3016ffb1db9b5p-13',
    '0x1.2cb5fc25dd3f4p-13', '0x1.2953ebe1c9d33p-13', '0x1.25fef60c3b41bp-13', '0x1.2298ab7018fe3p-13',
    '0x1.1f6a365a4ebb5p-13', '0x1.1cb5dd557a63dp-13', '0x1.1a0d590402a61p-13', '0x1.17d772d3a30bdp-13',
    '0x1.140e262f05242p-13', '0x1.10629cf9a63c9p-13', '0x1.0de3397258addp-13', '0x1.0b7330686086ap-13',
    '0x1.0902c358bb8dcp-13', '0x1.06977e12eb022p-13', '0x1.057d94f7f7e3ep-13', '0x1.02fc9882bfcddp-13',
    '0x1.008fe9212109ep-13', '0x1.fc6782e2b6bfep-14', '0x1.f7ec25cfd05f3p-14', '0x1.f3a29620d7569p-14',
    '0x1.ef98a48ecfcb6p-14', '0x1.eb3ecee8e5f9bp-14', '0x1.e72e32d7e7afap-14', '0x1.e370f9091d041p-14',
    '0x1.dfed7ccbf8de1p-14', '0x1.dc92e3e722cc4p-14', '0x1.d966c6fa34010p-14', '0x1.d65bca96023ecp-14',
    '0x1.d372420c90c15p-14', '0x1.d0ba1300d071dp-14', '0x1.ce2e14688b445p-14', '0x1.ca95edd3d580bp-14',
    '0x1.c7fe262028ebep-14', '0x1.c5657d1102aeep-14', '0x1.c32f17333a973p-14', '0x1.c1808cfdd3562p-14',
    '0x1.bfd812f998780p-14', '0x1.be50350735232p-14', '0x1.bcf0d06e0ffe3p-14', '0x1.bbce1179b351bp-14',
    '0x1.bac19889df745p-14', '0x1.b95510969dff0p-14', '0x1.b855453241c19p-14', '0x1.b76dec87476aap-14',
    '0x1.b695a37996145p-14', '0x1.b5eec67b73e59p-14', '0x1.b5884012e9af5p-14', '0x1.b51ad8041c2dcp-14',
    '0x1.b4aa97b21fb75p-14', '0x1.b425950b62979p-14', '0x1.b3f1bd8da05e9p-14', '0x1.b3cb887fdc9d4p-14',
    '0x1.b3a6bde7974b3p-14', '0x1.b39c9ba44eaf1p-14', '0x1.b39ea41340590p-14', '0x1.b3b0e2b7b6138p-14',
    '0x1.b3d54519d59a5p-14', '0x1.b408f7c23a127p-14', '0x1.b42060483aecfp-14', '0x1.b46f970a18a2ep-14',
    '0x1.b49b02c23ccb5p-14', '0x1.b510e26b38583p-14', '0x1.b55f7770cfdc1p-14', '0x1.b5b99a96b1414p-14',
    '0x1.b60ea07710432p-14', '0x1.b66a6d0003093p-14', '0x1.b6e3fd4326cfdp-14', '0x1.b747105f008d7p-14',
    '0x1.b797beee32359p-14', '0x1.b7c748e9639f7p-14', '0x1.b7f8c575883d7p-14', '0x1.b843d4ffc88c9p-14',
    '0x1.b8a2c78db961dp-14', '0x1.b90511d76e936p-14', '0x1.b95f0b8c7a4b3p-14', '0x1.b9adc52e50a87p-14',
    '0x1.ba0a7452dde6dp-14', '0x1.ba603e7f5d384p-14', '0x1.bacf4e039593fp-14', '0x1.bb01dd4247521p-14',
    '0x1.bb367f21c853dp-14', '0x1.bb862d63c46b3p-14', '0x1.bbd7cc2a25c3ap-14', '0x1.bc4207c5ae82cp-14',
    '0x1.bc6a4025aa708p-14', '0x1.bc5cd9133fa5ep-14', '0x1.bc547c58d557cp-14', '0x1.bbf6978cb730cp-14',
    '0x1.bbaef9bdea670p-14', '0x1.bb6a76326f404p-14', '0x1.bb186ef2dfbfep-14', '0x1.bab95935be8f3p-14',
    '0x1.ba5138b1ab386p-14', '0x1.b9d918cd3bae2p-14', '0x1.b948386c804e8p-14', '0x1.b8a8655a5fd12p-14',
    '0x1.b80e5b0b15a97p-14', '0x1.b6a868a071dfcp-14', '0x1.b5eb102da8e7fp-14', '0x1.b43f9199884b1p-14',
    '0x1.b264f4f30f1d7p-14', '0x1.b165c8b19295cp-14', '0x1.af8c40bc27444p-14', '0x1.aea39e6017024p-14',
    '0x1.acc68be8e23acp-14', '0x1.aac09112736eep-14', '0x1.a8951e461dbb6p-14', '0x1.a683146295bf2p-14',
    '0x1.a44ef1de410c2p-14', '0x1.a3a2f2f22f30ap-14', '0x1.a0e851f140459p-14', '0x1.9f697fb2482e5p-14',
    '0x1.9deecf40099e8p-14', '0x1.9c9da6550d220p-14', '0x1.9b47cc23aa0dcp-14', '0x1.99e8cd429221fp-14',
    '0x1.98938b5a8d2c0p-14', '0x1.95c2fc34190e8p-14', '0x1.9304081eed575p-14', '0x1.927f94a393868p-14',
    '0x1.8ff09338c46c2p-14', '0x1.8d6b783178c44p-14', '0x1.8ab51e7762c5cp-14', '0x1.881993f48767bp-14',
    '0x1.85f9fb22e5fe7p-14', '0x1.84797ec00e6e3p-14', '0x1.8302b411d91b2p-14', '0x1.81dd3a8486b2fp-14',
    '0x1.80ce4fea5bc6cp-14', '0x1.7fdbb5e9a22efp-14', '0x1.7eeb18ee39e31p-14', '0x1.7d6c7c28ef804p-14',
    '0x1.7beed3aec3548p-14', '0x1.7b5f3bd972e52p-14', '0x1.79b7ee6f58cfap-14', '0x1.78132ba6b6e95p-14',
    '0x1.76b4e1330ea22p-14', '0x1.75043daefc5bfp-14', '0x1.739e0ad64c746p-14', '0x1.72512a45e9103p-14',
    '0x1.7137eabdda71bp-14', '0x1.707584c9742b8p-14', '0x1.6fc8e77b83e4dp-14', '0x1.6f0b3d285a1b3p-14',
    '0x1.6ea356e3adb7ap-14', '0x1.6e85cf6391c79p-14', '0x1.6e79839a5941fp-14', '0x1.6e92ede1670cep-14',
    '0x1.6ee889491a9b0p-14', '0x1.6f78b1cef889dp-14', '0x1.7035918c7627ep-14', '0x1.71127a3751238p-14',
    '0x1.72001d6bf63f7p-14', '0x1.7308c514c6563p-14', '0x1.7425383017af2p-14', '0x1.757a2b7ca3de6p-14',
    '0x1.76fc63038b294p-14', '0x1.78a56b2a23398p-14', '0x1.79d6f0e98a0d1p-14', '0x1.7b1f060b3ec20p-14',
    '0x1.7c7c8daa9a5a5p-14', '0x1.7edccc3989d3ep-14', '0x1.818125971de80p-14', '0x1.84602f8f26e33p-14',
    '0x1.876afbc3816f1p-14', '0x1.8a9b3ad2aa44dp-14', '0x1.8df96d34a4766p-14', '0x1.914d9839c2dbdp-14',
    '0x1.956c34529ff08p-14', '0x1.9968854a80661p-14', '0x1.9d918c41d17aap-14', '0x1.a1e5348ac0de5p-14',
    '0x1.a660dc5ef8348p-14', '0x1.ab0449a7d1356p-14', '0x1.afcfc744ba0ffp-14', '0x1.b2676d271420bp-14',
    '0x1.b75cd947e4b07p-14', '0x1.b9bed94927129p-14', '0x1.bee7b90a6ef00p-14', '0x1.c434fd5d20219p-14',
    '0x1.c994ebda31d12p-14', '0x1.cf03b9dd2bba1p-14', '0x1.d3b4bce05a7a9p-14', '0x1.da08057267801p-14',
    '0x1.df965e64b673bp-14', '0x1.e54bd03dd5636p-14', '0x1.eb1c11a49e056p-14', '0x1.f102a1683a609p-14',
    '0x1.f7039d8e7de82p-14', '0x1.ff5d882e49c9dp-14', '0x1.02b9966ec4529p-13', '0x1.049ff731ad02bp-13',
    '0x1.07adf9ef0a4a9p-13', '0x1.0ac2dc3968292p-13', '0x1.0dd4b228f9485p-13', '0x1.10e3d3d9b0abep-13',
    '0x1.13efa647f128ep-13', '0x1.16f674bde2917p-13', '0x1.18c279369cd0cp-13', '0x1.1cf4ef7ea1dd8p-13',
    '0x1.1fd33ad015e55p-13', '0x1.22a46d944bd79p-13', '0x1.255f38c8cc19ap-13', '0x1.27ff37e3a25fap-13',
    '0x1.2a80269bc2e15p-13', '0x1.2ce106bf7987ap-13', '0x1.2f22c885f3ac3p-13', '0x1.314395591455ep-13',
    '0x1.33801b93b66bcp-13', '0x1.3510aaeb2e600p-13', '0x1.36ccee644d6ffp-13', '0x1.38713ada5ca4ep-13',
    '0x1.39fcf41afb283p-13', '0x1.3b6c37d511730p-13', '0x1.3c973a7ae9d9dp-13', '0x1.3df23c7cd2e82p-13',
    '0x1.3f02098a20862p-13', '0x1.3ff11ef7c70bbp-13', '0x1.40b9f8d13ae8fp-13', '0x1.415db2a351e54p-13',
    '0x1.41d96cfd086ebp-13', '0x1.422ac52ec153dp-13', '0x1.4251cfb5843bep-13', '0x1.4253701dc6251p-13',
    '0x1.4228ea29d30f3p-13', '0x1.41d8feeb4660bp-13', '0x1.4160abff4cf15p-13', '0x1.40bb8e17e7830p-13',
    '0x1.3fea5dde8adc9p-13', '0x1.3eee174962ac9p-13', '0x1.3dc9b77ebfba4p-13', '0x1.3c7f8eca0bc42p-13',
    '0x1.3b0b0a0fafd7dp-13', '0x1.39796b44071b4p-13', '0x1.37bec93d13aefp-13', '0x1.35e2c10937ce2p-13',
    '0x1.33e6a2c8c004ap-13', '0x1.31c93d6751d2ep-13', '0x1.2f8ade5ed16a3p-13', '0x1.2d2e7bde74b7dp-13',
    '0x1.2ad270a0b2bd9p-13', '0x1.281e5b42d567bp-13', '0x1.256d2cdd83e1cp-13', '0x1.22a68a4b6de4bp-13',
    '0x1.1fc55f9ecc5d7p-13', '0x1.1cd40b947ac3ep-13', '0x1.19cb9e914b031p-13', '0x1.16b3e39132cc7p-13',
    '0x1.138b703e1f8cap-13', '0x1.1053bac84982cp-13', '0x1.0d124cf6eb535p-13', '0x1.09bfff2200994p-13',
    '0x1.0660688e9dbc8p-13', '0x1.02f12c0bfa6b9p-13', '0x1.feefe2f856293p-14', '0x1.f7de2d1974ed6p-14',
    '0x1.f0cee446fdfb8p-14', '0x1.e988369654b96p-14', '0x1.e24b81903a5a5p-14', '0x1.db00d503c2a6bp-14',
    '0x1.d3a3f8631f99bp-14', '0x1.cc2e9b42506acp-14', '0x1.c4b4d3e0253d6p-14', '0x1.bd323ef577690p-14',
    '0x1.b5aa11e0a34b0p-14', '0x1.ae1f4cd411725p-14', '0x1.a68b5ee62d89ap-14', '0x1.9f01feee40cc8p-14',
    '0x1.977cd25ba47d2p-14', '0x1.8ff5125a3c0e1p-14', '0x1.8887a98f8355ap-14', '0x1.811c2f860bd0bp-14',
    '0x1.79bd6188e8ea7p-14', '0x1.727588371063dp-14', '0x1.6b2a495941b59p-14', '0x1.63f83cc9f494bp-14',
    '0x1.5cd7ddc03efd7p-14', '0x1.55c13590669c3p-14', '0x1.4f5e603924e4bp-14', '0x1.4911a6e4f0db7p-14',
    '0x1.42d155817f730p-14', '0x1.3c9e24715929ap-14', '0x1.3681b2d4f483ep-14', '0x1.3073d5d6fa09dp-14',
    '0x1.2a756604af064p-14', '0x1.248f17c15a649p-14', '0x1.1ed2a3a6d1682p-14', '0x1.1925b17a9c011p-14',
    '0x1.13887b96d9bc1p-14', '0x1.0e0407af322aep-14', '0x1.098e9a7048866p-14', '0x1.0520a69aef1b6p-14',
    '0x1.00c0fd80b3381p-14', '0x1.f8df8cda91c07p-15', '0x1.f05a3e1393722p-15', '0x1.e7f25228826a8p-15',
    '0x1.dfa82b377a135p-15', '0x1.d769e36da9cbbp-15', '0x1.cf56df440cfadp-15', '0x1.c74e9424bcdabp-15',
    '0x1.bf61b013effe4p-15', '0x1.b793830f6342dp-15', '0x1.a8340f2aeb207p-15', '0x1.99260b14d3332p-15',
    '0x1.907b40b6aa25ap-15', '0x1.880fe81665c4ep-15', '0x1.7a2df6fa85f22p-15', '0x1.6cae1d2bfd444p-15',
    '0x1.660a3c5da71ffp-15', '0x1.5f835454a6784p-15', '0x1.58c0b4a7b738dp-15', '0x1.520d39459fea6p-15',
    '0x1.4b85d8f216739p-15', '0x1.450db50a4969dp-15', '0x1.3eb2fe9632dcep-15', '0x1.38759213d3d75p-15',
    '0x1.32553aa6396a9p-15', '0x1.2c44b3fdb51d2p-15', '0x1.25e427c6aac91p-15', '0x1.1f95225e3f250p-15',
    '0x1.19724857ae711p-15', '0x1.1363276f5ebd2p-15', '0x1.0c200a3fdce53p-15', '0x1.0503a8ab67e05p-15',
    '0x1.fc1b54a9da85cp-16', '0x1.ee9417a79a290p-16', '0x1.e157d1a41f110p-16', '0x1.d4659f422a8e4p-16',
    '0x1.c7bcc5fb346c1p-16', '0x1.bb5c807817af7p-16', '0x1.b027cfa03101fp-16', '0x1.a534b77690838p-16',
    '0x1.9a80c050fbdadp-16', '0x1.900b0edea04e1p-16', '0x1.85d2f0a73e4eep-16', '0x1.7bc1eff54d584p-16',
    '0x1.7202550a4fd9dp-16', '0x1.686f3659b9461p-16', '0x1.5be4405e15a64p-16', '0x1.4f9c2414fa002p-16',
    '0x1.43d11a9ebb3d4p-16', '0x1.385aa593486f9p-16', '0x1.2ceb842b91ab0p-16', '0x1.21e2b880e86c1p-16',
    '0x1.173dccf2e57adp-16', '0x1.0ce8cc2875cecp-16', '0x1.02f32ba9caba9p-16', '0x1.f2b44b8fec2ccp-17',
    '0x1.e016553f69e75p-17', '0x1.ce295a4727f14p-17', '0x1.c172600956c97p-17', '0x1.b4fe313c0591ep-17',
    '0x1.a8fe4ad591234p-17', '0x1.9d34f795611c8p-17', '0x1.91be7f79af96bp-17', '0x1.86b4dd174c2e6p-17',
    '0x1.7139d1df7b15bp-17', '0x1.6678a0456953dp-17', '0x1.5c1f3a76b14d9p-17', '0x1.52120ef2a5b84p-17',
    '0x1.4835e9b2c857ap-17', '0x1.3ea33095c56bfp-17', '0x1.355835a3ce9aep-17', '0x1.2c533cac9ac52p-17',
    '0x1.23a0b5a7a9cfbp-17', '0x1.152e54af4acc7p-17', '0x1.0763673c9d47ap-17', '0x1.f49d562b91838p-18',
    '0x1.dba86cbb2a53bp-18', '0x1.c3dbdb1f7fb82p-18', '0x1.ad2c85b60e840p-18', '0x1.978f106b74bf5p-18',
    '0x1.82f851beb2490p-18', '0x1.76f9acc0fc4c2p-18', '0x1.6b700f954e97dp-18', '0x1.60a974546138ap-18',
    '0x1.56556be5d735cp-18', '0x1.427b23243b463p-18', '0x1.38d393a0b0329p-18', '0x1.2f8c6396848a3p-18',
    '0x1.1dd89524733ddp-18', '0x1.0d158f7835c7dp-18', '0x1.fa717cced46a3p-19', '0x1.dca3f9040637cp-19',
    '0x1.c0a9f3f907c05p-19', '0x1.a60bb7c5210e0p-19', '0x1.8d1594aed64dcp-19', '0x1.758689c39056bp-19',
    '0x1.5f73c03c1a5dap-19', '0x1.4aa0ff9c3f5c7p-19', '0x1.36fda07a7f57bp-19', '0x1.247a4efc57bf2p-19',
    '0x1.130852c2cde08p-19', '0x1.029978b56a0d4p-19', '0x1.e6404aea42ebbp-20', '0x1.c95b2ab526fe9p-20',
    '0x1.adf0a34a7be45p-20', '0x1.942738b4411cep-20', '0x1.7bea8a922435ap-20', '0x1.6524d63c8bf05p-20',
    '0x1.4f8f32dc2c53dp-20', '0x1.3bd66d37d56f5p-20', '0x1.2926cc8fdd852p-20', '0x1.1b8c0235d6694p-20',
    '0x1.0ec8aa44fa021p-20', '0x1.ed44d3f0529d0p-21', '0x1.d672e41db3ffcp-21', '0x1.c1057f35079ccp-21',
    '0x1.98cc067787a74p-21', '0x1.7ff2b3c6cb4f7p-21', '0x1.68e510093fbbep-21', '0x1.5319b96eb166ap-21',
    '0x1.3eb85108b7732p-21', '0x1.2b764c3bac817p-21', '0x1.1977b59490056p-21', '0x1.0878c68327e13p-21',
    '0x1.f0d85c0e9f5f7p-22', '0x1.d2e471ba7493ap-22', '0x1.b69f31ec1a918p-22', '0x1.9c42edf3d0760p-22',
    '0x1.83640a9907ddfp-22', '0x1.6bed26304152ap-22', '0x1.55cdb867c2a1dp-22', '0x1.4136aa43b05cep-22',
    '0x1.2e35764b44187p-22', '0x1.0ae297608f284p-22', '0x1.f49197a09dd86p-23', '0x1.d70ce3bf38d06p-23',
    '0x1.9fe27fe028fb4p-23', '0x1.6f5d909657a5ep-23', '0x1.4601881129ae3p-23', '0x1.21b1bcfab7eafp-23',
    '0x1.01498f2dd1eaap-23', '0x1.c8bec77d3403cp-24', '0x1.be8379eeb08cbp-24', '0x1.8a8d1fdc18471p-24',
    '0x1.5c6a9dd08807cp-24', '0x1.33808481b186bp-24', '0x1.0f977d171d2b3p-24', '0x1.dfa101f0ca47bp-25',
    '0x1.a7faccf15d723p-25', '0x1.76d17580caa47p-25', '0x1.4af2194038dc7p-25', '0x1.24ad03c171a6cp-25',
    '0x1.0294b714bae93p-25', '0x1.c92a9cec4aa11p-26', '0x1.946e913a09806p-26', '0x1.6589c596cd599p-26',
    '0x1.3c66bb47a63d0p-26', '0x1.17e16bb85e571p-26', '0x1.eef6e477d92c8p-27', '0x1.b58936936131dp-27',
    '0x1.836b2f2dd587cp-27', '0x1.5715dbcc601b0p-27', '0x1.2fe0f77887a3cp-27', '0x1.0d410cbd27addp-27',
    '0x1.e0a67b26d5580p-28', '0x1.79c21e462f159p-28', '0x1.288aa8f79c7cap-28', '0x1.d279696193468p-29',
    '0x1.6f5c8ad545733p-29', '0x1.2112dc0083c43p-29', '0x1.c844ff7b70612p-30', '0x1.676e96cc3ef11p-30',
    '0x1.1baad8802ec0dp-30', '0x1.c12a7da9d1b61p-31', '0x1.644569442105ep-31', '0x1.19ef4546f038fp-31',
    '0x1.bf661bfcbb1afp-32', '0x1.62eee85a1f341p-32', '0x1.1aae9772b34ddp-32', '0x1.d01c4c08ca441p-33',
    '0x1.46e74bc3a8382p-33', '0x1.cdc9bf4102e20p-34', '0x1.46500cbf01ab9p-34', '0x1.d255cd986661ap-35',
    '0x1.4aa9a022eda5ep-35', '0x1.d5abf499655bfp-36', '0x1.4f47da6c94230p-36', '0x1.e4dda2d9227fap-37',
    '0x1.5d83e7a1fabf0p-37', '0x1.f2cfdec1eb437p-38', '0x1.6652c9ff8e5dap-38', '0x1.023272d275b6ep-38',
    '0x1.74dba4d98920bp-39', '0x1.100951a1e67f2p-39', '0x1.87b1010eb7565p-40', '0x1.1d26df8bacc73p-40',
    '0x1.9f5c88c419e30p-41', '0x1.2d117eff6fb1cp-41', '0x1.b61994e24eed6p-42', '0x1.4e3876dc27196p-42',
    '0x1.f9d8eb3f5dc58p-43', '0x1.725a3e8540153p-43', '0x1.1805cb5e819fap-43', '0x1.b1955bed2bcdep-44',
    '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44',
    '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44', '0x1.b1955bed2bcdep-44',
    '0x1.c3a3d71e19130p-44'
]


if __name__ == '__main__':
    result = verify(dict(RAD=RAD, PM=PM, ZM=ZM, X=XHEX, U=UHEX),
                    log=lambda msg: print(msg, flush=True))
    if not result['ok']:
        raise ArithmeticError('the exterior or the finite-square certificate failed')
    assert PI_UP > pi_enclosure()[1]
    low = bcc_lower()
    places = 24
    mantissa = low.numerator * 10**places // low.denominator
    lower = f'{mantissa // 10**places}.{mantissa % 10**places:0{places}d}'
    print(json.dumps({'interval': [lower, upper_decimal(result['cube'],12)]}))
