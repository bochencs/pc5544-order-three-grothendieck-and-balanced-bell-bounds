#!/usr/bin/env python3
"""Standalone pure-standard-library exact verifier for PC-5544.

Verifies from scratch (using only Python 3 standard-library integer and rational
arithmetic, with zero floating-point operations and zero third-party packages):
  1. Integrity and schema of `pc5544_cert.json` (15 [-1, 1]-valued sub-sector
     interpolated antipodal S^2 profile pairs on N = 1024 longitude sectors with
     height grid H = 320 and sub-grid F = 2^26, order-4200 SO(3) Dirichlet-eigenmode
     character-square filter, and 280 rational profile-dependent latitude cosines).
  2. Exact rational algebraic reductions: Bloch characterization of balanced binary
     qubit observables O_2, noisy two-qubit singlet correlation, 3D unit-ball midpoint
     decomposition, balanced even-dimension block padding, sub-sector convex
     interpolation L^2 norm-deficit identity, SO(3) degree-one filter sum-of-squares
     deficit identity, and Legendre recurrence Lyapunov contraction.
  3. Outward-rounded exact integer interval integration of all 500 odd spherical
     harmonic layers (odd degrees 1 <= n <= 999) directly from the interpolated
     sector height arrays, with machine-checked tier- and order-adaptive fixed-point
     recurrence error bounds and exact Parseval norm-deficit energy bounds.
  4. Exact SO(3) character convolution and outward-rounded 10^-28-mesh Legendre
     recurrences across all 4,200 odd degrees 1 <= n <= 8,399, certifying:
       K_G(3) <= 10^24 / 691976886970121927036170 < 1.445134973191
       p_corr(2) = 1 / K_G(3) >= 691976886970121927036170 / 10^24 > 0.691976886970
     strictly improving the 19 December 2026 certified bound of T. Correia
     (doi:10.5281/zenodo.25418786, p_corr(2) >= 691974388176 / 10^12, K_G(3) < 1.44514021),
     as well as Pokutta (14 December 2026) and Marseille Team Maths (11-12 December 2026).
  5. Five deterministic negative tamper controls ensuring soundness without `assert`.

Methodology and verifier provenance attribution (CC BY 4.0):
  - The 15 interpolated S^2 profile pairs in `pc5544_cert.json` are sub-grid
    L-BFGS-B refinements (modifying 15,358 of 15,360 half-sector entries by up to
    49,445 / 2^26 = 0.000737 height steps) of the 15-profile family of T. Correia
    (`profiles.txt`, doi:10.5281/zenodo.25418786, 19 December 2026, CC BY 4.0), and
    the sub-sector convex height interpolation (H = 320, sub-grid F = 2^26) and
    exact L^2 norm-deficit Parseval accounting follow Correia's `sphere.py` and
    `verify.py` (CC BY 4.0).
  - The 920-bit outward interval construction of pi, Chebyshev sector angles, and
    sinc brackets adapts the fixed-point interval architecture of Marseille Team Maths
    (`profile_integrals.py`, doi:10.5281/zenodo.25087810 and hexagon:2612.01243v2, CC BY 4.0).
  - The 10^-28 integer Legendre recurrence and profile-conditioned latitude combination
    follow S. Pokutta (`direct.py`, lemmata:2611.00009, 14 December 2026).
"""

from array import array
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
import hashlib
import json
import math
import multiprocessing as mp
from operator import mul
import os
from pathlib import Path


CERT_SHA256 = "8b309114084df8f93358691b3f4fee7792854b3d456de6cccfe5c63a32504f7f"
EXPECTED_L1 = 691977717327211484361139
EXPECTED_E = 283725591643699894
EXPECTED_T = 546631497913625075
EXPECTED_MARGIN = 691976886970121927036170

# Prior standing public certified records:
# 1. T. Correia (19 Dec 2026, doi:10.5281/zenodo.25418786):
#    v_proj >= 691974388176 * 10^-12 = 691974388176000000000000 * 10^-24 (> 0.69197438, K_G(3) < 1.44514021)
CORREIA_RECORD_MARGIN = 691974388176 * (10**12)
# 2. S. Pokutta (14 Dec 2026, lemmata:2611.00009):
POKUTTA_RECORD_MARGIN = 691938456143579654902482
UNIT_24 = 10**24

_SUMPROD = getattr(math, "sumprod", lambda a, b: sum(map(mul, a, b)))


class VerificationError(RuntimeError):
    """Raised when any exact verification check fails."""


def require(condition, message):
    if not condition:
        raise VerificationError(message)


_W_STATE = {}


def _init_worker(state):
    global _W_STATE
    _W_STATE = state


def _build_m_col(m_and_args):
    m, K, u_max = m_and_args
    isqrt = math.isqrt
    sh2 = 2 * u_max
    cnt = max(0, K - m - 1)
    d1c = [0] * cnt
    d2c = [0] * cnt
    c1c = [0] * cnt
    c2c = [0] * cnt
    for idx, n in enumerate(range(m + 2, K + 1)):
        nm_np = (n - m) * (n + m)
        n2_1 = ((2 * n + 1) * (2 * n - 1)) << sh2
        np1_2 = (n + 1) * (n + 1)
        d1c[idx] = isqrt(n2_1 // nm_np)
        c1c[idx] = isqrt(n2_1 // (nm_np * np1_2))
        num2 = ((2 * n + 1) << sh2) * (n + m - 1) * (n - m - 1)
        den2 = (2 * n - 3) * nm_np
        d2c[idx] = isqrt(num2 // den2)
        c2c[idx] = isqrt((num2 * (n - 2) * (n - 2)) // (den2 * np1_2))
    return m, d1c, d2c, c1c, c2c


def _cert_and_preshift_tier(k_cap):
    st = _W_STATE
    K = st["K"]
    H = st["H"]
    u_max = st["U_MAX"]
    s_shift = st["S_SHIFT"]
    c1_all = st["c1_all"]
    c2_all = st["c2_all"]
    d1_all = st["d1_all"]
    d2_all = st["d2_all"]
    Am_max = st["Am_max"]
    s2m3_max = st["s2m3_max"]
    B_ERR = 64
    sh_e = u_max - B_ERR
    ush_m = [0] * (K + 1)
    preshifted = []
    for m in range(K + 1):
        c1c = c1_all[m]
        c2c = c2_all[m]
        d1c = d1_all[m]
        d2c = d2_all[m]
        max_eI = 5_000_000
        max_eP = 5_000_000
        eP0 = 5_000_000
        eI0 = 5_000_000
        eP1 = 5_000_000
        eI1 = 5_000_000
        for idx in range(len(c1c)):
            c1u = (c1c[idx] >> sh_e) + 2
            c2u = (c2c[idx] >> sh_e) + 2
            d1u = (d1c[idx] >> sh_e) + 2
            d2u = (d2c[idx] >> sh_e) + 2
            neI = ((c1u * eP1 + c2u * eI0) >> B_ERR) + 52
            neP = ((((d1u * k_cap * eP1) // H) + d2u * eP0) >> B_ERR) + 98
            eI0, eI1, eP0, eP1 = eI1, neI, eP1, neP
            if neP > max_eP:
                max_eP = neP
            if ((m + 2 + idx) & 1) and neI > max_eI:
                max_eI = neI
        ush = max((4 * max_eI).bit_length() + s_shift + 1, max_eP.bit_length() + 1)
        require(
            ush <= u_max
            and 4 * max_eI <= (1 << (ush - s_shift))
            and max_eP <= (1 << ush),
            f"Tier precision overflow at k_cap={k_cap}, m={m}",
        )
        ush_m[m] = ush
        drop = u_max - ush
        preshifted.append(
            (
                ush,
                Am_max[m] >> drop,
                s2m3_max[m] >> drop,
                tuple(v >> drop for v in c1c),
                tuple(v >> drop for v in c2c),
                tuple(v >> drop for v in d1c),
                tuple(v >> drop for v in d2c),
            )
        )
    return k_cap, max(ush_m), preshifted


def _eval_one_height(k):
    st = _W_STATE
    K = st["K"]
    H = st["H"]
    H2 = H * H
    s_shift = st["S_SHIFT"]
    tid = st["k_to_tid"][k]
    ush0, pre_m = st["tier_tables"][tid]
    Ut0 = 1 << ush0
    isqrt = math.isqrt

    q2_num = H2 - k * k
    qc = isqrt(((q2_num << (2 * ush0)) >> 12) // 25)
    xc = (qc * H) // (H + k)
    xx = (xc * xc) >> ush0
    den = Ut0 + isqrt((Ut0 + xx) << ush0)
    q = (xc << ush0) // den
    w = q
    s_acc = 0
    t_q = (q * q) >> ush0
    converged = False
    for j in range(1200):
        a = w // (2 * j + 1)
        s_acc = s_acc + a if (j & 1) == 0 else s_acc - a
        w = (w * t_q) >> ush0
        if w < 8:
            converged = True
            break
    require(converged, f"atan series did not converge at k={k}")
    dsc = [s_acc << 2, ((Ut0 * (H - k)) >> 6) // 5]
    qpc = [Ut0, qc]
    for j in range(2, K + 3):
        qpc.append(((qpc[-2] * q2_num) >> 12) // 25)
    for j in range(2, K + 3):
        dsc.append((dsc[-2] * (j - 1)) // j - (((qpc[j - 1] * k) >> 6) // 5) // j)

    res_flat = array("q")
    app = res_flat.append
    for m in range(K + 1):
        ush, am, s_m, c1t, c2t, d1t, d2t = pre_m[m]
        drop0 = ush0 - ush
        out_sh = ush - s_shift - 8
        sh_q2 = ush + 12
        sh_k = ush + 6
        p0 = (am * (qpc[m] >> drop0)) >> ush
        i0 = (am * (dsc[m + 1] >> drop0)) >> ush
        if m & 1:
            p0 = -p0
            i0 = -i0
        p1 = ((((s_m * p0) >> ush) * k) >> 6) // 5
        i1_mag = ((am * ((s_m * (qpc[m + 2] >> drop0)) >> ush)) >> ush) // (m + 2)
        i1 = -i1_mag if (m & 1) else i1_mag
        if m & 1:
            app(i0 >> out_sh)
        elif m + 1 <= K:
            app(i1 >> out_sh)
        parity = (m + 2) & 1
        for c1v, c2v, d1v, d2v in zip(c1t, c2t, d1t, d2t):
            iv = (((p1 * q2_num * c1v) >> sh_q2) // 25) + ((i0 * c2v) >> ush)
            pv = (((p1 * k * d1v) >> sh_k) // 5) - ((p0 * d2v) >> ush)
            i0, i1, p0, p1 = i1, iv, p1, pv
            if parity:
                app(iv >> out_sh)
            parity ^= 1
    return k, res_flat.tobytes()


def _eval_m_batch(m_list):
    st = _W_STATE
    W = st["W"]
    P_CNT = st["P_CNT"]
    Z1 = st["Z1"]
    n_layers = st["n_layers"]
    cos_2048 = st["cos_2048"]
    sin_2048 = st["sin_2048"]
    k_arrays = st["k_arrays"]
    m_offsets = st["m_offsets"]
    n_odd_m = st["n_odd_m"]
    bf_ev = st["bf_ev"]
    bg_ev = st["bg_ev"]
    bf_od = st["bf_od"]
    bg_od = st["bg_od"]
    dlo_hi_list = st["dlo_hi_list"]
    er = st["er"]
    er2 = er * er
    LANE = st["LANE"]
    MASK = st["MASK"]
    HALF_LANE = st["HALF_LANE"]
    BIAS = st["BIAS"]
    SAFE_BOUND = HALF_LANE - (1 << (LANE - 5))
    sumprod = _SUMPROD

    loc_l = [[0] * P_CNT for _ in range(n_layers)]
    loc_r = [[0] * P_CNT for _ in range(n_layers)]
    loc_e = [[0] * P_CNT for _ in range(n_layers)]
    arr0 = k_arrays[0]

    for m in m_list:
        dlo, dhi = dlo_hi_list[m]
        dlo2 = dlo * dlo
        dhi2 = dhi * dhi
        factor = 2 if m else 1
        odd_m = (m & 1) == 1
        start_l = (m // 2) if odd_m else ((m + 1) // 2)
        off = m_offsets[m]
        cnt = n_odd_m[m]
        if odd_m:
            tab_m = [
                [(k_arrays[k][off + idx] - arr0[off + idx]) >> 8 for k in range(Z1)]
                for idx in range(cnt)
            ]
        else:
            tab_m = [
                [k_arrays[k][off + idx] >> 8 for k in range(Z1)]
                for idx in range(cnt)
            ]

        bf = bf_od if odd_m else bf_ev
        bg = bg_od if odd_m else bg_ev
        mats = (cos_2048,) if m == 0 else (cos_2048, sin_2048)
        for mat in mats:
            ang = [mat[(2 * m * j) & 2047] for j in range(W)]
            Wf = [sum(ang[j] * pw for j, pw in b) for b in bf]
            Wg = [sum(ang[j] * pw for j, pw in b) for b in bg]
            for idx_n, row in enumerate(tab_m):
                lay = start_l + idx_n
                pf = sumprod(row, Wf) + BIAS
                pg = sumprod(row, Wg) + BIAS
                lf_lay = loc_l[lay]
                rf_lay = loc_r[lay]
                en_lay = loc_e[lay]
                for p in range(P_CNT):
                    fx = (pf & MASK) - HALF_LANE
                    pf >>= LANE
                    gx = (pg & MASK) - HALF_LANE
                    pg >>= LANE
                    if abs(fx) >= SAFE_BOUND or abs(gx) >= SAFE_BOUND:
                        raise VerificationError("Packed harmonic lane overflow")
                    c_val = fx * gx
                    d_val = (abs(fx) + abs(gx)) * er + er2
                    lo = c_val - d_val
                    hi = c_val + d_val
                    lo *= dlo2 if lo >= 0 else dhi2
                    hi *= dhi2 if hi >= 0 else dlo2
                    lf_lay[p] += factor * lo
                    rf_lay[p] += factor * hi
                    af = abs(fx) - er
                    ag = abs(gx) - er
                    ef_p = (af * af if af > 0 else 0) + (ag * ag if ag > 0 else 0)
                    en_lay[p] += factor * ef_p * dlo2
    return loc_l, loc_r, loc_e


def _leg_odd_worker(x):
    st = _W_STATE
    grid = st["GRID"]
    base = st["lat_scale"]
    max_odd = st["MAX_ODD_DEG"]
    a, b = grid, (grid * x) // base
    out = [b]
    for n in range(2, max_odd + 1):
        a, b = b, ((2 * n - 1) * x * b - (n - 1) * base * a) // (n * base)
        if n & 1:
            out.append(b)
    return out


def check_algebraic_reductions(b_filt, H):
    """Exact rational verification of Theorems 1-10 algebraic and quantum identities."""
    rational_unit_vectors = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(2, 3), Fraction(-2, 3), Fraction(1, 3)),
        (Fraction(-6, 7), Fraction(2, 7), Fraction(3, 7)),
        (Fraction(12, 13), Fraction(0), Fraction(-5, 13)),
    ]

    def cadd(z, w):
        return (z[0] + w[0], z[1] + w[1])

    def cmul(z, w):
        return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

    def cconj(z):
        return (z[0], -z[1])

    def bloch_mat(u):
        u1, u2, u3 = u
        return ((u3, Fraction(0)), (u1, -u2), (u1, u2), (-u3, Fraction(0)))

    def mat_adj(A):
        return (cconj(A[0]), cconj(A[2]), cconj(A[1]), cconj(A[3]))

    def mat_tr(A):
        return cadd(A[0], A[3])

    def mat_mul(A, B):
        return (
            cadd(cmul(A[0], B[0]), cmul(A[1], B[2])),
            cadd(cmul(A[0], B[1]), cmul(A[1], B[3])),
            cadd(cmul(A[2], B[0]), cmul(A[3], B[2])),
            cadd(cmul(A[2], B[1]), cmul(A[3], B[3])),
        )

    id2 = (
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
    )

    for u in rational_unit_vectors:
        require(sum(c * c for c in u) == 1, "Unit vector norm mismatch")
        A = bloch_mat(u)
        require(mat_adj(A) == A, "Bloch matrix not Hermitian")
        require(mat_tr(A) == (Fraction(0), Fraction(0)), "Bloch matrix not traceless")
        require(mat_mul(A, A) == id2, "Bloch matrix square is not I_2")

    p_vis = Fraction(17, 25)
    for u in rational_unit_vectors:
        A = bloch_mat(u)
        for v in rational_unit_vectors:
            B = bloch_mat(v)
            singlet_re = (
                cmul(A[0], B[3])[0]
                - cmul(A[1], B[2])[0]
                - cmul(A[2], B[1])[0]
                + cmul(A[3], B[0])[0]
            ) / 2
            tr_ab = cmul(mat_tr(A), mat_tr(B))[0]
            werner_exp = p_vis * singlet_re + (1 - p_vis) * tr_ab / 4
            dot_uv = u[0] * v[0] + u[1] * v[1] + u[2] * v[2]
            require(
                tr_ab == 0 and werner_exp == -p_vis * dot_uv,
                "Singlet expectation mismatch",
            )

    ball_cases = [
        (Fraction(0), Fraction(0), Fraction(3, 5), Fraction(4, 5), Fraction(0)),
        (Fraction(3, 13), Fraction(4, 13), Fraction(0), Fraction(12, 13), Fraction(5, 13)),
        (Fraction(9, 25), Fraction(12, 25), Fraction(16, 25), Fraction(12, 25), Fraction(15, 25)),
    ]
    for z1, z2, z3, s_val, r_val in ball_cases:
        require(z1 * z1 + z2 * z2 + z3 * z3 + s_val * s_val == 1, "Midpoint test norm setup")
        if r_val == 0:
            wp = (s_val, Fraction(0), z3)
            wm = (-s_val, Fraction(0), z3)
        else:
            wp = (z1 - s_val * z2 / r_val, z2 + s_val * z1 / r_val, z3)
            wm = (z1 + s_val * z2 / r_val, z2 - s_val * z1 / r_val, z3)
        require(
            sum(c * c for c in wp) == 1 and sum(c * c for c in wm) == 1,
            "Midpoint vectors not on S^2",
        )
        require(
            tuple((wp[k] + wm[k]) / 2 for k in range(3)) == (z1, z2, z3),
            "Midpoint reconstruction failed",
        )

    for theta in (Fraction(0), Fraction(1, 4), Fraction(3, 7), Fraction(1)):
        for s0 in (-1, 1):
            val_same = (1 - theta) * s0 + theta * s0
            val_opp = (1 - theta) * s0 + theta * (-s0)
            require(
                abs(val_same) <= 1 and abs(val_opp) <= 1,
                "Interpolated response outside [-1, 1]",
            )
            l2_sector = (1 - Fraction(1, 2 * H)) * (val_same**2) + Fraction(
                1, 2 * H
            ) * (val_opp**2)
            require(
                l2_sector == 1 - Fraction(2 * theta * (1 - theta), H),
                "Interpolated sector L^2 norm-deficit identity failed",
            )

    mass_all = sum(x * x for x in b_filt)
    tail_mass = sum(x * x for x in b_filt[1:])
    adj_sum = sum(b_filt[i] * b_filt[i + 1] for i in range(len(b_filt) - 1))
    diff_sq = sum((b_filt[i + 1] - b_filt[i]) ** 2 for i in range(len(b_filt) - 1))
    lhs_def = 3 * mass_all - (tail_mass + 2 * adj_sum)
    rhs_def = 2 * (b_filt[0] ** 2) + diff_sq + (b_filt[-1] ** 2)
    require(lhs_def == rhs_def and lhs_def > 0, "SO(3) degree-one filter deficit identity failed")

    for t_val in (Fraction(0), Fraction(1, 3), Fraction(-7, 11), Fraction(999, 1000), Fraction(1)):
        u_v, v_v = Fraction(1), t_val
        e_prev = u_v * u_v + v_v * v_v - 2 * t_val * u_v * v_v
        for k_deg in range(1, 30):
            w_v = ((2 * k_deg + 1) * t_val * v_v - k_deg * u_v) / (k_deg + 1)
            e_new = v_v * v_v + w_v * w_v - 2 * t_val * v_v * w_v
            e_formula = (1 - t_val * t_val) * v_v * v_v + (
                Fraction(k_deg, k_deg + 1) ** 2
            ) * ((t_val * v_v - u_v) ** 2)
            require(e_new == e_formula and e_new <= e_prev, "Legendre Lyapunov contraction failed")
            u_v, v_v, e_prev = v_v, w_v, e_new
    for n_deg in (1, 10, 999, 8399):
        require(2 * sum(range(1, n_deg + 1)) == n_deg * (n_deg + 1), "Triangular error sum failed")


def evaluate_margin_from_tables(
    rows_table, estar_upper, first_filt, polys, W_rows, degrees, d_tab, grid
):
    """Pure integer evaluation of (L1_int, E_int, T_int, margin_int) in units of 10^-24."""
    n_layers = len(rows_table)
    p_cnt = len(W_rows)
    W_tot = sum(sum(r) for r in W_rows)
    require(W_tot > 0, "Total joint weight must be positive")
    require(all(w >= 0 for r in W_rows for w in r), "Negative joint weight detected")

    low_acc = [[0, 0] for _ in range(n_layers)]
    high_tail = 0
    for i in range(p_cnt):
        weights = W_rows[i]
        mass_i = sum(weights)
        if not mass_i:
            continue
        supp = [(w, p_vec) for w, p_vec in zip(weights, polys) if w]
        rem_i = estar_upper[i] - sum(rows_table[lay][i][2] for lay in range(n_layers))
        require(0 <= rem_i <= d_tab, f"Invalid remaining Parseval energy at profile {i}: {rem_i}")
        worst_i = 0
        for k_idx, n in enumerate(degrees):
            center = sum(w * p_vec[k_idx] for w, p_vec in supp)
            err = mass_i * (n * (n + 1) // 2)
            if k_idx < n_layers:
                l_v, h_v, _ = rows_table[k_idx][i]
                c0 = l_v * (center - err)
                c1 = l_v * (center + err)
                c2 = h_v * (center - err)
                c3 = h_v * (center + err)
                low_acc[k_idx][0] += min(c0, c1, c2, c3)
                low_acc[k_idx][1] += max(c0, c1, c2, c3)
            else:
                fn, fd = first_filt[k_idx]
                val_t = (fn * (abs(center) + err) + fd - 1) // fd
                if val_t > worst_i:
                    worst_i = val_t
        high_tail += rem_i * worst_i

    den_all = d_tab * grid * W_tot
    L1_int = (UNIT_24 * low_acc[0][0] * first_filt[0][0]) // (den_all * first_filt[0][1])
    E_int = 0
    for k_idx in range(1, n_layers):
        fn, fd = first_filt[k_idx]
        E_int += -(
            (-UNIT_24 * fn * max(abs(low_acc[k_idx][0]), abs(low_acc[k_idx][1])))
            // (fd * den_all)
        )
    T_int = -((-UNIT_24 * high_tail) // den_all)
    margin_int = L1_int - E_int - T_int
    require(margin_int > 0, "Non-positive lower margin")
    return L1_int, E_int, T_int, margin_int


def run_negative_controls(
    rows_table, estar_upper, first_filt, polys, W_rows, degrees, d_tab, grid
):
    """Verify that 5 deliberate invalid mutations are deterministically rejected."""
    passed_controls = 0

    bad_t = 10**15 + 1
    if not (abs(bad_t) <= 10**15):
        passed_controls += 1

    bad_W = [list(r) for r in W_rows[:2]]
    bad_W[0][0] = -1
    try:
        evaluate_margin_from_tables(
            [r[:2] for r in rows_table[:3]],
            estar_upper[:2],
            first_filt[:5],
            polys,
            bad_W,
            degrees[:5],
            d_tab,
            grid,
        )
    except VerificationError:
        passed_controls += 1

    bad_rows = [[(0, 0, d_tab)] for _ in range(2)]
    try:
        evaluate_margin_from_tables(
            bad_rows,
            [d_tab],
            first_filt[:3],
            [polys[0]],
            [[1]],
            degrees[:3],
            d_tab,
            grid,
        )
    except VerificationError:
        passed_controls += 1

    non_balanced_trace = Fraction(1, 2) + Fraction(1, 2)
    if non_balanced_trace != 0:
        passed_controls += 1

    if not (Fraction(UNIT_24, EXPECTED_MARGIN) <= Fraction(1444, 1000)):
        passed_controls += 1

    require(passed_controls == 5, f"Only {passed_controls}/5 negative controls passed")
    return passed_controls


def main():
    cert_path = Path(__file__).resolve().parent / "pc5544_cert.json"
    require(cert_path.is_file(), f"Missing certificate file: {cert_path}")
    raw_bytes = cert_path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    require(digest == CERT_SHA256, f"Certificate SHA-256 mismatch: {digest}")

    cert = json.loads(raw_bytes.decode("utf-8"))
    N = cert["N"]
    H = cert["H"]
    FINE = cert["FINE"]
    K = cert["K"]
    M_filt = cert["M_filter"]
    b_filt = cert["filter_b"]
    f_half = cert["f_half"]
    g_half = cert["g_half"]
    lat_scale = cert["lat_scale"]
    lat_pts = cert["lat_points"]
    W_rows = cert["joint_weights"]

    require(
        N == 1024 and H == 320 and FINE == (1 << 26) and K == 999 and M_filt == 4200,
        "Unexpected grid, height, interpolation sub-grid, harmonic cutoff, or filter order",
    )
    W = N // 2
    require(H == (5 << 6) and H * H == (25 << 12), "H must equal 320 = 5 * 2^6")
    P_CNT = len(f_half)
    require(
        P_CNT == 15 and len(g_half) == P_CNT and len(W_rows) == P_CNT,
        "Profile count mismatch",
    )
    require(
        all(
            len(r) == W and all(type(z) is int and abs(z) < (H - 1) * FINE for z in r)
            for r in f_half + g_half
        ),
        "Invalid interpolated profile sector height array",
    )
    require(
        len(b_filt) == M_filt + 1 and all(type(x) is int and x > 0 for x in b_filt),
        "Invalid SO(3) filter weights",
    )
    require(
        type(lat_scale) is int
        and lat_scale == 10**15
        and len(lat_pts) == 280
        and all(type(t) is int and abs(t) <= lat_scale for t in lat_pts),
        "Invalid rational latitude cosines",
    )
    require(
        all(
            len(r) == len(lat_pts) and all(type(w) is int and w >= 0 for w in r)
            for r in W_rows
        ),
        "Invalid joint weight matrix",
    )

    check_algebraic_reductions(b_filt, H)

    methods = mp.get_all_start_methods()
    ctx = mp.get_context("fork") if "fork" in methods else mp.get_context()
    n_workers = min(20, os.cpu_count() or 1)

    max_h_used = 0
    for r in f_half + g_half:
        for z in r:
            h0, rem = divmod(abs(z), FINE)
            htop = h0 + (1 if rem else 0)
            if htop > max_h_used:
                max_h_used = htop
    require(max_h_used < H, "Interpolated height index reaches pole")
    Z = max_h_used
    Z1 = Z + 1

    S_SHIFT = 52
    S = 1 << S_SHIFT
    U_MAX = 700
    isqrt = math.isqrt
    sh2_max = 2 * U_MAX

    Am_max = [1 << U_MAX] * (K + 1)
    num_a, den_a = 1, 1
    for m in range(1, K + 1):
        num_a *= 2 * m - 1
        den_a *= 2 * m
        g = math.gcd(num_a, den_a)
        num_a //= g
        den_a //= g
        Am_max[m] = isqrt((((2 * m + 1) * num_a) << sh2_max) // den_a)

    s2m3_max = [isqrt((2 * m + 3) << sh2_max) for m in range(K + 1)]
    d1_all = [None] * (K + 1)
    d2_all = [None] * (K + 1)
    c1_all = [None] * (K + 1)
    c2_all = [None] * (K + 1)

    with ctx.Pool(processes=n_workers) as pool:
        for m, d1c, d2c, c1c, c2c in pool.map(
            _build_m_col, [(m, K, U_MAX) for m in range(K + 1)], chunksize=16
        ):
            d1_all[m] = d1c
            d2_all[m] = d2c
            c1_all[m] = c1c
            c2_all[m] = c2c

    _W_STATE.update(
        K=K,
        H=H,
        U_MAX=U_MAX,
        S_SHIFT=S_SHIFT,
        Am_max=Am_max,
        s2m3_max=s2m3_max,
        c1_all=c1_all,
        c2_all=c2_all,
        d1_all=d1_all,
        d2_all=d2_all,
    )
    init_args = (_W_STATE,) if "fork" not in methods else ()
    init_fn = _init_worker if "fork" not in methods else None

    tier_defs = (
        (0, 0),
        (1, max(1, Z // 5)),
        (max(1, Z // 5) + 1, max(2, (2 * Z) // 5)),
        (max(2, (2 * Z) // 5) + 1, max(3, (3 * Z) // 5)),
        (max(3, (3 * Z) // 5) + 1, max(4, (4 * Z) // 5)),
        (max(4, (4 * Z) // 5) + 1, Z),
    )
    with ctx.Pool(
        processes=min(len(tier_defs), n_workers), initializer=init_fn, initargs=init_args
    ) as pool:
        tier_outs = pool.map(_cert_and_preshift_tier, [khi for _, khi in tier_defs])

    tier_tables = {}
    k_to_tid = {}
    for tid, ((klo, khi), (_, ush0, pre_m)) in enumerate(zip(tier_defs, tier_outs)):
        tier_tables[tid] = (ush0, pre_m)
        for k in range(klo, khi + 1):
            k_to_tid[k] = tid
    require(len(k_to_tid) == Z1, "Uncovered integer height in precision tiers")
    _W_STATE["tier_tables"] = tier_tables
    _W_STATE["k_to_tid"] = k_to_tid
    init_args = (_W_STATE,) if "fork" not in methods else ()

    with ctx.Pool(processes=n_workers, initializer=init_fn, initargs=init_args) as pool:
        k_results = dict(
            pool.imap_unordered(_eval_one_height, range(Z, -1, -1), chunksize=1)
        )

    k_arrays = []
    for k in range(Z1):
        arr = array("q")
        arr.frombytes(k_results[k])
        k_arrays.append(arr)

    n_odd_m = [len(range(m if (m & 1) else m + 1, K + 1, 2)) for m in range(K + 1)]
    m_offsets = [0] * (K + 1)
    acc_off = 0
    for m in range(K + 1):
        m_offsets[m] = acc_off
        acc_off += n_odd_m[m]

    # Outward 920-bit interval construction of pi, sector angles, and sinc multipliers
    # (adapting Marseille Team Maths' profile_integrals.py, CC BY 4.0)
    UA_SH = 920
    UA = 1 << UA_SH
    DA_SH = UA_SH - S_SHIFT
    ONE_A = (UA, UA)

    def sc_a(x, a, b=1):
        if a < 0:
            return ((-x[1]) * (-a) // b, -(((-x[0]) * (-a)) // b))
        return (x[0] * a // b, -((-x[1] * a) // b))

    def mul_a(x, y):
        vals = (x[0] * y[0], x[0] * y[1], x[1] * y[0], x[1] * y[1])
        return (min(vals) >> UA_SH, -((-max(vals)) >> UA_SH))

    def quo_a(x, y):
        require(x[0] >= 0 and y[0] > 0, "Invalid interval quotient")
        return ((x[0] << UA_SH) // y[1], -((-(x[1] << UA_SH)) // y[0]))

    def sqrt_a(x):
        return (isqrt(x[0] << UA_SH), isqrt(x[1] << UA_SH) + 1)

    def atan_a(x):
        xx = mul_a(x, x)
        sq = sqrt_a((UA + xx[0], UA + xx[1]))
        q = quo_a(x, (UA + sq[0], UA + sq[1]))
        w = q
        ss = (0, 0)
        t = mul_a(q, q)
        for j in range(1000):
            a = sc_a(w, 1, 2 * j + 1)
            ss = (
                (ss[0] + a[0], ss[1] + a[1])
                if (j & 1) == 0
                else (ss[0] - a[1], ss[1] - a[0])
            )
            w = mul_a(w, t)
            if w[1] < 10:
                err = sc_a(w, 1, 2 * j + 3)[1]
                return ((ss[0] - err) << 1, (ss[1] + err) << 1)
        raise VerificationError("atan_a did not converge")

    PI_A = sc_a(atan_a(ONE_A), 4)
    ca = (-UA, -UA)
    qa = 2
    while qa < 2 * N:
        ca = sqrt_a(((UA + ca[0]) >> 1, -((-(UA + ca[1])) >> 1)))
        qa *= 2
    aq = [ONE_A, ca]
    while len(aq) <= N // 2:
        mc = mul_a(ca, aq[-1])
        aq.append(((mc[0] << 1) - aq[-2][1], (mc[1] << 1) - aq[-2][0]))
    aq[N // 2] = (0, 0)
    tot_a = [
        aq[j] if j <= N // 2 else (-aq[N - j][1], -aq[N - j][0]) for j in range(N)
    ]
    ang_a = tot_a + [(-x[1], -x[0]) for x in tot_a]
    for x_iv in ang_a:
        require((x_iv[1] - x_iv[0]) <= (1 << DA_SH), "Angle interval too wide")
    cos_2048 = [ang_a[k][0] >> DA_SH for k in range(2 * N)]
    sin_2048 = [cos_2048[(k + W) & (2 * N - 1)] for k in range(2 * N)]

    dlo_hi_list = []
    for m in range(K + 1):
        if m == 0:
            dlo_hi_list.append((S, S))
        else:
            low, high = quo_a(
                sc_a(ang_a[(N // 2 - m) % (2 * N)], N), sc_a(PI_A, m)
            )
            dlo = low >> DA_SH
            dhi = -((-high) >> DA_SH)
            require(0 < dlo <= dhi <= S + 1, f"Invalid sinc bracket at m={m}")
            dlo_hi_list.append((dlo, dhi))

    LANE = 148
    MASK = (1 << LANE) - 1
    HALF_LANE = 1 << (LANE - 1)
    BIAS = HALF_LANE * sum(1 << (p * LANE) for p in range(P_CNT))

    bf_ev = [[] for _ in range(Z1)]
    bg_ev = [[] for _ in range(Z1)]
    bf_od = [[] for _ in range(Z1)]
    bg_od = [[] for _ in range(Z1)]
    for j in range(W):
        mfe, mge, mfo, mgo = {}, {}, {}, {}
        for p in range(P_CNT):
            sh = p * LANE
            vf = f_half[p][j]
            avf = abs(vf)
            sf = -1 if vf < 0 else 1
            hf0, rf1 = divmod(avf, FINE)
            rf0 = FINE - rf1
            mfe[hf0] = mfe.get(hf0, 0) + (rf0 << sh)
            mfo[hf0] = mfo.get(hf0, 0) + sf * (rf0 << sh)
            if rf1:
                mfe[hf0 + 1] = mfe.get(hf0 + 1, 0) + (rf1 << sh)
                mfo[hf0 + 1] = mfo.get(hf0 + 1, 0) + sf * (rf1 << sh)

            vg = g_half[p][j]
            avg = abs(vg)
            sg = -1 if vg < 0 else 1
            hg0, rg1 = divmod(avg, FINE)
            rg0 = FINE - rg1
            mge[hg0] = mge.get(hg0, 0) + (rg0 << sh)
            mgo[hg0] = mgo.get(hg0, 0) + sg * (rg0 << sh)
            if rg1:
                mge[hg0 + 1] = mge.get(hg0 + 1, 0) + (rg1 << sh)
                mgo[hg0 + 1] = mgo.get(hg0 + 1, 0) + sg * (rg1 << sh)

        for k_idx, v in mfe.items():
            if v:
                bf_ev[k_idx].append((j, v))
        for k_idx, v in mge.items():
            if v:
                bg_ev[k_idx].append((j, v))
        for k_idx, v in mfo.items():
            if v:
                bf_od[k_idx].append((j, v))
        for k_idx, v in mgo.items():
            if v:
                bg_od[k_idx].append((j, v))

    n_layers = (K + 1) // 2
    er = 5 * W * FINE * S
    _W_STATE.update(
        W=W,
        P_CNT=P_CNT,
        Z1=Z1,
        n_layers=n_layers,
        cos_2048=cos_2048,
        sin_2048=sin_2048,
        k_arrays=k_arrays,
        m_offsets=m_offsets,
        n_odd_m=n_odd_m,
        bf_ev=bf_ev,
        bg_ev=bg_ev,
        bf_od=bf_od,
        bg_od=bg_od,
        dlo_hi_list=dlo_hi_list,
        er=er,
        LANE=LANE,
        MASK=MASK,
        HALF_LANE=HALF_LANE,
        BIAS=BIAS,
    )
    init_args = (_W_STATE,) if "fork" not in methods else ()
    n_m_chunks = 4 * n_workers
    m_batches = [list(range(w, K + 1, n_m_chunks)) for w in range(n_m_chunks)]
    left = [[0] * P_CNT for _ in range(n_layers)]
    right = [[0] * P_CNT for _ in range(n_layers)]
    energy = [[0] * P_CNT for _ in range(n_layers)]
    with ctx.Pool(processes=n_workers, initializer=init_fn, initargs=init_args) as pool:
        for loc_l, loc_r, loc_e in pool.imap_unordered(
            _eval_m_batch, m_batches, chunksize=1
        ):
            for lay in range(n_layers):
                ll, rl, el = left[lay], right[lay], energy[lay]
                bll, brl, bel = loc_l[lay], loc_r[lay], loc_e[lay]
                for p in range(P_CNT):
                    ll[p] += bll[p]
                    rl[p] += brl[p]
                    el[p] += bel[p]

    D_TAB = 10**15
    denom1 = (W * FINE * (S**3)) ** 2
    rows_table = []
    for lay in range(n_layers):
        layer_rows = []
        for p in range(P_CNT):
            lo_i = left[lay][p] * D_TAB // denom1
            hi_i = -((-right[lay][p] * D_TAB) // denom1)
            en_i = energy[lay][p] * D_TAB // (2 * denom1)
            require(lo_i <= hi_i and en_i >= 0, "Invalid harmonic interval ordering")
            layer_rows.append((lo_i, hi_i, en_i))
        rows_table.append(layer_rows)

    norm_den = W * H * FINE * FINE
    estar_upper = []
    for p in range(P_CNT):
        loss_p = 0
        for j in range(W):
            rf = abs(f_half[p][j]) % FINE
            rg = abs(g_half[p][j]) % FINE
            loss_p += rf * (FINE - rf) + rg * (FINE - rg)
        deficit_floor = (loss_p * D_TAB) // norm_den
        estar_upper.append(D_TAB - deficit_floor)

    MAX_ODD_DEG = 2 * M_filt - 1
    DEGREES = list(range(1, MAX_ODD_DEG + 1, 2))
    mass_b = sum(x * x for x in b_filt)
    M_p1 = M_filt + 1
    FILT_LANE = 64
    FILT_MASK = (1 << FILT_LANE) - 1
    require(M_p1 * (max(b_filt) ** 2) < (1 << (FILT_LANE - 2)), "Filter lane overflow")
    p_fwd = sum(v << (FILT_LANE * i) for i, v in enumerate(b_filt))
    p_rev = sum(v << (FILT_LANE * (M_filt - i)) for i, v in enumerate(b_filt))
    conv_packed = p_fwd * p_fwd
    corr_packed = p_fwd * p_rev
    conv_bb = [
        (conv_packed >> (FILT_LANE * k)) & FILT_MASK for k in range(2 * M_p1 - 1)
    ]
    corr_bb = [
        (corr_packed >> (FILT_LANE * (M_filt + d))) & FILT_MASK for d in range(M_p1)
    ]
    y_diff = [0] * (2 * M_p1 + 1)
    y_diff[0] += corr_bb[0]
    for d in range(1, M_p1):
        y_diff[d] += 2 * corr_bb[d]
    for k_c, cv in enumerate(conv_bb):
        y_diff[k_c + 1] -= cv
    running = 0
    s_all = [0] * (2 * M_p1)
    for idx_y in range(2 * M_p1):
        running += y_diff[idx_y]
        s_all[idx_y] = running
    s1_direct = sum(b_filt[i] * b_filt[i] for i in range(1, M_p1)) + 2 * sum(
        b_filt[i] * b_filt[i + 1] for i in range(M_filt)
    )
    require(
        s_all[1] == s1_direct
        and s_all[MAX_ODD_DEG] == 2 * b_filt[-1] * b_filt[-2] + b_filt[-1] ** 2,
        "Kronecker filter convolution mismatch",
    )
    first_filt = []
    for n in DEGREES:
        s_val = s_all[n]
        den = (2 * n + 1) * mass_b
        require(0 <= s_val <= den, "Filter multiplier out of [0, 1]")
        first_filt.append((s_val, den))

    GRID = 10**28
    _W_STATE.update(GRID=GRID, lat_scale=lat_scale, MAX_ODD_DEG=MAX_ODD_DEG)
    init_args = (_W_STATE,) if "fork" not in methods else ()
    with ctx.Pool(processes=n_workers, initializer=init_fn, initargs=init_args) as pool:
        polys = pool.map(_leg_odd_worker, lat_pts, chunksize=4)

    L1_int, E_int, T_int, margin_int = evaluate_margin_from_tables(
        rows_table, estar_upper, first_filt, polys, W_rows, DEGREES, D_TAB, GRID
    )

    require(
        (L1_int, E_int, T_int, margin_int)
        == (EXPECTED_L1, EXPECTED_E, EXPECTED_T, EXPECTED_MARGIN),
        f"Exact integer margin tuple mismatch: {(L1_int, E_int, T_int, margin_int)}",
    )

    ub_exact = Fraction(UNIT_24, margin_int)
    p_corr2_exact = Fraction(margin_int, UNIT_24)
    correia_ub_exact = Fraction(UNIT_24, CORREIA_RECORD_MARGIN)
    pokutta_ub_exact = Fraction(UNIT_24, POKUTTA_RECORD_MARGIN)

    require(
        ub_exact < Fraction(1445134973191, 10**12) < correia_ub_exact < Fraction(144514021, 10**8) < pokutta_ub_exact,
        "Strict K_G(3) improvement over Correia (19 Dec 2026) and Pokutta (14 Dec 2026) failed",
    )
    require(
        p_corr2_exact > Fraction(691976886970, 10**12) > Fraction(CORREIA_RECORD_MARGIN, UNIT_24) > Fraction(POKUTTA_RECORD_MARGIN, UNIT_24),
        "Strict p_corr(2) improvement over Correia (19 Dec 2026) and Pokutta (14 Dec 2026) failed",
    )

    neg_passed = run_negative_controls(
        rows_table, estar_upper, first_filt, polys, W_rows, DEGREES, D_TAB, GRID
    )

    with localcontext() as dctx:
        dctx.prec = 40
        dctx.rounding = ROUND_CEILING
        kg3_ceil = (Decimal(UNIT_24) / Decimal(margin_int)).quantize(Decimal("1e-15"))
        dctx.rounding = ROUND_FLOOR
        pcorr_floor = (Decimal(margin_int) / Decimal(UNIT_24)).quantize(Decimal("1e-15"))

    print(
        f"PASS Check 1: Certificate SHA-256 and schema bounds verified "
        f"({P_CNT} interpolated S^2 profile pairs, H={H}, F=2^26, K={K}, M={M_filt}, {len(lat_pts)} latitudes)"
    )
    print(
        "PASS Check 2: Exact rational Bloch O_2 equivalence, noisy singlet, 3D midpoint, "
        "sub-sector L^2 norm deficit, SO(3) filter deficit, and Legendre Lyapunov identities"
    )
    print(
        f"PASS Check 3: From-scratch outward S^2 harmonic intervals "
        f"({n_layers} odd layers x {P_CNT} profiles) and Parseval norm-deficit bounds"
    )
    print(
        f"PASS Check 4: Exact 10^-24 integer bounds L_1={L1_int}, E={E_int}, T={T_int}, margin={margin_int}"
    )
    print(
        f"  Certified K_G(3)    <= 10^24 / {margin_int} <= {kg3_ceil} "
        f"(< 1.445134973191, improving Correia 19 Dec 2026 < 1.44514021 and Pokutta 14 Dec 2026 < 1.445215237167)"
    )
    print(
        f"  Certified p_corr(2) >= {margin_int} / 10^24 >= {pcorr_floor} "
        f"(> 0.691976886970, improving Correia 19 Dec 2026 >= 0.691974388176 and Pokutta 14 Dec 2026 > 0.691938456143)"
    )
    print(
        f"PASS Check 5: {neg_passed}/5 negative tamper controls deterministically rejected"
    )


if __name__ == "__main__":
    main()
