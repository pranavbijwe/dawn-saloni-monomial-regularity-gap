#!/usr/bin/env python3
"""Exact verifier for PACKAGER WIN #29: Dawn--Saloni Conjecture B (`conjgap`,
arXiv:2612.35244v1).

All computations over Z are exact (Python integers, bitmask semigroups,
Dijkstra Apéry sets, SymPy polynomial expansion). No floating point is used
for any certificate.

Sections:
  1. Raw-definition engine (zero lemmas) and positive controls:
     Example D(i), D(ii), Theorem E (j=3), Example F (non-CM), r=0.
  2. Raw-definition zero-lemma brute force on the parametric family r=1..5.
  3. Exhaustive Q-enumeration + Apéry verification for r=1..20.
  4. Exact SymPy symbolic verification of all identities/inequalities for
     every r >= 5 (p >= 13).
  5. Red-Beam calibration: 7 planted-error / hypothesis-drop mutations.
"""

import heapq
import math
import sys
import time

import sympy as sp

INF = 10**18


# =============================================================================
# 1. RAW-DEFINITION ENGINE (NO LEMMAS, NO APERY SHORTCUTS)
# =============================================================================

def semigroup_table(gens, limit):
    """in_sg[u] iff u in <gens>, for 0 <= u <= limit (raw DP)."""
    pos = sorted(set(g for g in gens if g > 0))
    in_sg = bytearray(limit + 1)
    in_sg[0] = 1
    for u in range(1, limit + 1):
        for g in pos:
            if g > u:
                break
            if in_sg[u - g]:
                in_sg[u] = 1
                break
    return in_sg


def raw_frobenius(gens, d):
    """Certify max(Z \\ <gens>) from the raw definition: find a gap followed
    by d consecutive semigroup elements (d in <gens>)."""
    pos = sorted(set(g for g in gens if g > 0))
    if 1 in pos:
        return -1, semigroup_table(gens, d)
    cap = max(4 * d, 200)
    while True:
        tbl = semigroup_table(gens, cap)
        run = 0
        for u in range(cap + 1):
            if tbl[u]:
                run += 1
                if run >= d:
                    phi = u - d
                    assert phi == -1 or tbl[phi] == 0
                    assert all(tbl[x] == 1 for x in range(phi + 1, phi + d + 1))
                    return phi, tbl
            else:
                run = 0
        cap *= 2
        if cap > 50_000_000:
            raise RuntimeError("Frobenius search exceeded cap")


def raw_is_split_level(n, d, sig, th):
    """Exact split-level test from the raw definition (interval witness)."""
    assert n >= 1
    nd = n * d
    last_kind = 0
    last_u = -1
    for u in range(nd + 1):
        in_s = bool(sig[u])
        in_t = bool(th[nd - u])
        if in_s and in_t:
            last_kind = 0
            last_u = -1
        elif in_s:
            if last_kind == 2:
                a, b = last_u, u
                assert 0 <= a <= b <= nd
                assert any(sig[x] for x in range(a, b + 1))
                assert any(th[nd - x] for x in range(a, b + 1))
                assert not any(sig[x] and th[nd - x] for x in range(a, b + 1))
                return True, (a, b)
            last_kind = 1
            last_u = u
        elif in_t:
            if last_kind == 1:
                a, b = last_u, u
                assert 0 <= a <= b <= nd
                assert any(sig[x] for x in range(a, b + 1))
                assert any(th[nd - x] for x in range(a, b + 1))
                assert not any(sig[x] and th[nd - x] for x in range(a, b + 1))
                return True, (a, b)
            last_kind = 2
            last_u = u
    return False, None


def raw_invariants(S):
    """Compute phi_S, phi_T, a_1, a_2, r_J, CM, M(I), regF, regR, gap purely
    from the definitions (bitmask nS and D_n = Sigma cap (nd - Theta))."""
    S = sorted(set(S))
    assert len(S) >= 3 and S[0] == 0 and math.gcd(*S) == 1
    d = S[-1]
    T = sorted(set(d - s for s in S))

    phi_S, _ = raw_frobenius(S, d)
    phi_T, _ = raw_frobenius(T, d)
    n_frob_bound = (phi_S + phi_T + 1) // d if (phi_S + phi_T + 1) >= 0 else 0

    # nS bitmasks until stabilization (n+1)S = nS U (nS + d)
    nS_masks = [1]
    r_J = None
    n = 0
    while True:
        prev = nS_masks[-1]
        nxt = 0
        for s in S:
            nxt |= (prev << s)
        nS_masks.append(nxt)
        if r_J is None and nxt == (prev | (prev << d)):
            r_J = n
        n += 1
        if r_J is not None and n >= max(r_J + 2, n_frob_bound + 3, 2):
            break
    max_n = n

    U_max = max(max_n * d, phi_S + d + 5, phi_T + d + 5, 2 * d)
    sig = semigroup_table(S, U_max)
    th = semigroup_table(T, U_max)

    if phi_S >= 0:
        assert sig[phi_S] == 0 and all(sig[u] == 1 for u in range(phi_S + 1, U_max + 1))
    if phi_T >= 0:
        assert th[phi_T] == 0 and all(th[u] == 1 for u in range(phi_T + 1, U_max + 1))

    # a_2 from raw definition: exists u not in Sigma and nd-u not in Theta
    a_2 = None
    for nn in range(n_frob_bound + 2, -3, -1):
        lo = nn * d - phi_T
        hi = phi_S
        found = False
        for u in range(lo, hi + 1):
            in_s = (u >= 0 and bool(sig[u]))
            v = nn * d - u
            in_t = (v >= 0 and bool(th[v]))
            if (not in_s) and (not in_t):
                found = True
                break
        if found:
            a_2 = nn
            break
    assert a_2 is not None

    min_cert_n = max(r_J, (phi_S + phi_T) // d + 2 if phi_S + phi_T >= 0 else 1)

    def build_masks(sig_arr, th_arr):
        sig_m = int("".join("1" if b else "0" for b in reversed(sig_arr)), 2)
        th_rev = int("".join("1" if b else "0" for b in th_arr), 2)
        return sig_m, th_rev

    sig_mask, th_rev = build_masks(sig, th)
    a_1 = None
    reg_F_alt = None
    nn = 0
    while True:
        while len(nS_masks) - 1 < nn:
            prev = nS_masks[-1]
            nxt = 0
            for s in S:
                nxt |= (prev << s)
            nS_masks.append(nxt)
        nd = nn * d
        if nd > U_max:
            U_max = max(2 * nd, nd + d + 5)
            sig = semigroup_table(S, U_max)
            th = semigroup_table(T, U_max)
            sig_mask, th_rev = build_masks(sig, th)
        mask = nS_masks[nn]
        d_mask = sig_mask & (th_rev >> (U_max - nd))
        assert (mask & ~d_mask) == 0
        diff_mask = d_mask & ~mask
        if diff_mask:
            a_1 = nn
        else:
            if nn >= r_J and reg_F_alt is None:
                reg_F_alt = nn
            if nn >= min_cert_n:
                break
        nn += 1

    cm = (a_1 is None)

    M = 0
    M_witness = None
    for nn in range(n_frob_bound, 0, -1):
        ok, wit = raw_is_split_level(nn, d, sig, th)
        if ok:
            M = nn
            M_witness = wit
            break
    if n_frob_bound + 1 >= 1:
        ok_above, _ = raw_is_split_level(n_frob_bound + 1, d, sig, th)
        assert not ok_above

    reg_F = max((a_1 + 1 if a_1 is not None else -INF), a_2 + 2)
    reg_R = max(reg_F, M + 1)
    assert reg_F == reg_F_alt
    return dict(S=S, d=d, phi_S=phi_S, phi_T=phi_T, r_J=r_J,
                a_1=a_1, a_2=a_2, cm=cm, M=M, M_witness=M_witness,
                reg_F=reg_F, reg_R=reg_R, gap=reg_R - reg_F)


# =============================================================================
# 2. PARAMETRIC FAMILY AND APERY / EXHAUSTIVE Q CHECKER
# =============================================================================

def family_params(r):
    assert r >= 1
    k = r + 1
    p = 2 * r + 3
    q = 3 * p - 1
    A = p * (q - p)
    if r <= 4:
        small = {1: (7, 563, 25), 2: (6, 971, 32),
                 3: (14, 3481, 91), 4: (22, 8039, 174)}
        t, d, m = small[r]
    else:
        t = 2 * p - 21
        d = 6 * p**3 - 63 * p**2 + 26 * p - 2
        assert (3 * p**2 - 33 * p + 28) % 2 == 0
        m = (3 * p**2 - 33 * p + 28) // 2
    K = 2 + t * p
    return dict(r=r, k=k, p=p, q=q, A=A, t=t, K=K, d=d, m=m)


def apery_dijkstra(gens, d):
    w = [INF] * d
    w[0] = 0
    pos = sorted(set(g for g in gens if g > 0 and g % d != 0))
    pq = [(0, 0)]
    while pq:
        dist, rem = heapq.heappop(pq)
        if dist != w[rem]:
            continue
        for g in pos:
            nd = dist + g
            nr = (rem + g) % d
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return w


def verify_family_deep(r):
    P = family_params(r)
    p, q, k, A, K, d, m = P['p'], P['q'], P['k'], P['A'], P['K'], P['d'], P['m']
    assert q == 6 * r + 8 == 3 * p - 1
    assert p == 2 * k + 1
    assert math.gcd(p, q) == 1
    assert d == p * (q - p) + q * K
    assert k * d - m * A == 1
    assert math.gcd(m, d) == 1
    assert math.gcd(p * m, q * m, d) == 1

    F = p * q - p - q
    h = p**2 - 4 * p + 1
    assert F == 3 * p**2 - 5 * p + 1 == h + A
    assert h > 0
    assert m > 0 and m <= K
    assert 0 < p * m < q * m < d
    assert d - q * m >= 2
    assert d > F and d > q

    inv_p_mod_q = pow(p, -1, q)

    def canonical_coords(N):
        j = (N * inv_p_mod_q) % q
        k0 = (N - p * j) // q
        assert p * j + q * k0 == N
        return j, k0

    def in_P(N):
        if N < 0:
            return False
        _, k0 = canonical_coords(N)
        return k0 >= 0

    def cost_P(N):
        j, k0 = canonical_coords(N)
        assert k0 >= 0
        return j + k0

    # (MON) on every residue class mod pq
    min_diff = INF
    for j in range(q):
        N = p * j
        diff = cost_P(N + d) - cost_P(N)
        expected = (K + q - p) if j < p else K
        assert diff == expected
        min_diff = min(min_diff, diff)
    assert min_diff == K >= m

    # Exhaustive Q = {N in P : N - d not in P}
    Q = [N for N in range(0, d + F + 1) if in_P(N) and not in_P(N - d)]
    assert len(Q) == d
    assert max(Q) == d + F
    assert (d + h) in Q and (d + F) in Q

    Cmax_pred = K + q - 2
    max_c = -1
    max_nodes = []
    for N in Q:
        cn = cost_P(N)
        if cn > max_c:
            max_c = cn
            max_nodes = [N]
        elif cn == max_c:
            max_nodes.append(N)
    assert max_c == Cmax_pred
    assert set(max_nodes) == {d + h, d + F}

    for N in Q:
        if N < d:
            assert cost_P(N) <= K + q - 3

    # Strict V(N_T) > V(N) for every N in Q \ {N_T}
    N_T = d + h
    V_NT = (Cmax_pred - 1) * d - m * N_T
    for N in Q:
        if N == N_T:
            continue
        VN = (cost_P(N) - 1) * d - m * N
        assert V_NT > VN

    # Small-p margins (exact minima 17, 62, 98, 213)
    min_small_margin = None
    if p in (5, 7, 9, 11):
        margins = []
        for j in range(q):
            X = p * (q - p - j)
            fl = (X - 1) // q
            k0_max = K + fl
            Nj = p * j + q * k0_max
            assert 0 <= Nj < d and Nj + q >= d
            sj = d - Nj
            assert 1 <= sj <= q
            Dj = Cmax_pred - (j + k0_max)
            margins.append(Dj * A - k * (h + sj))
        min_small_margin = min(margins)
        expected_min = {5: 17, 7: 62, 9: 98, 11: 213}[p]
        assert min_small_margin == expected_min
        assert min_small_margin > 0

    # Independent Apéry calculation of phi_S, phi_T, a_2, split witness
    S = [0, p * m, q * m, d]
    T = [0, d - q * m, d - p * m, d]
    w = apery_dijkstra(S, d)
    tau = apery_dijkstra(T, d)
    phi_S = max(w) - d
    phi_T = max(tau) - d
    assert phi_S == m * (d + F) - d
    assert phi_T == V_NT
    assert phi_S >= 1 and phi_T >= 1

    max_apery_sum = max(w[c] + tau[(d - c) % d] for c in range(d))
    assert max_apery_sum % d == 0
    a2_plus_2 = max_apery_sum // d
    assert a2_plus_2 == Cmax_pred

    assert phi_S + phi_T + 1 == (Cmax_pred + k - 2) * d
    n0 = Cmax_pred + k - 2
    assert n0 >= 1

    u = phi_S
    v = phi_S + 1
    assert 0 <= u < v <= n0 * d
    assert u < w[u % d]                 # u not in Sigma
    assert v >= w[v % d]                # v in Sigma
    assert n0 * d - u >= tau[(n0 * d - u) % d]   # n0*d - u in Theta
    assert n0 * d - v < tau[(n0 * d - v) % d]    # n0*d - v not in Theta
    gap = (n0 + 1) - a2_plus_2
    assert gap == r
    return dict(r=r, p=p, d=d, Cmax=Cmax_pred, n0=n0,
                phi_S=phi_S, phi_T=phi_T, min_small_margin=min_small_margin)


# =============================================================================
# 3. EXACT SYMPY SYMBOLIC PROOF FOR ALL r >= 5 (p >= 13)
# =============================================================================

def symbolic_proof_all_r_ge_5():
    p = sp.Symbol('p', integer=True)
    k = (p - 1) / sp.Integer(2)
    q = 3 * p - 1
    A = p * (q - p)
    t = 2 * p - 21
    K = 2 + t * p
    d_def = sp.expand(p * (q - p) + q * K)
    d_claim = 6 * p**3 - 63 * p**2 + 26 * p - 2
    assert sp.simplify(d_def - d_claim) == 0

    m = (3 * p**2 - 33 * p + 28) / sp.Integer(2)
    n_int = sp.Symbol('n_int', integer=True)
    assert sp.simplify(((3 * (2*n_int + 1)**2 - 33 * (2*n_int + 1) + 28) / 2)
                       - (6 * n_int**2 - 27 * n_int - 1)) == 0

    assert sp.simplify(k * d_def - m * A - 1) == 0
    h = p**2 - 4 * p + 1
    F = sp.expand(p * q - p - q)
    assert sp.simplify(F - (3 * p**2 - 5 * p + 1)) == 0
    assert sp.simplify(F - (h + A)) == 0

    u = sp.Symbol('u', nonnegative=True)

    def certify_pos_from(expr, p0, name):
        poly = sp.Poly(sp.expand(expr.subs(p, p0 + u)), u)
        coeffs = poly.all_coeffs()
        const = coeffs[-1]
        assert all(c >= 0 for c in coeffs) and const > 0, (
            f"Positivity cert failed for {name} at p>={p0}: coeffs={coeffs}")
        return coeffs

    certify_pos_from(h, 5, "h > 0")
    certify_pos_from(2 * m, 13, "m > 0")
    certify_pos_from(2 * (K - m), 13, "K - m >= 0")
    assert sp.simplify(2 * (K - m) - (p**2 - 9 * p - 24)) == 0
    certify_pos_from(2 * (d_def - q * m) - 4, 13, "d - qm >= 2")
    assert sp.simplify(2 * (d_def - q * m) - (3 * p**3 - 24 * p**2 - 65 * p + 24)) == 0
    certify_pos_from(d_def - F, 13, "d > F")
    certify_pos_from(F - q, 5, "F > q")
    certify_pos_from(d_def - q, 13, "d > q")

    lam = k / A
    assert sp.simplify(lam * A - k) == 0
    num_lam_q = sp.expand(2 * p * (2 * p - 1) - (p - 1) * (3 * p - 1))
    assert sp.simplify(num_lam_q - (p**2 + 2 * p - 1)) == 0
    certify_pos_from(num_lam_q, 5, "1 - lambda*q > 0")
    num_lam_p = sp.expand(2 * p * (2 * p - 1) - p * (p - 1))
    assert sp.simplify(num_lam_p - (3 * p**2 - p)) == 0
    certify_pos_from(num_lam_p, 5, "1 - lambda*p > 0")

    # Cleared upper (6) coefficients A - k p and A - k q are positive
    certify_pos_from(sp.expand(A - k * p), 5, "A - k*p > 0")
    certify_pos_from(sp.expand(A - k * q), 5, "A - k*q > 0")

    # (4) and lower (6) strict numerators
    num_4 = sp.expand(3 * (p**2 - 4 * p + 2) - (p - 4) * (3 * p - 1))
    assert sp.simplify(num_4 - (p + 2)) == 0
    certify_pos_from(num_4, 1, "(4) strict bound")
    num_6 = sp.expand(2 * (p - 4) * (2 * p - 1) - 3 * (p - 1)**2)
    assert sp.simplify(num_6 - (p**2 - 12 * p + 5)) == 0
    certify_pos_from(num_6, 13, "(6) lower bound for p >= 13")

    Cmax = K + q - 2
    phi_S = sp.expand(m * (d_def + F) - d_def)
    phi_T = sp.expand((Cmax - 1) * d_def - m * (d_def + h))
    certify_pos_from(phi_S, 13, "phi_S > 0")
    certify_pos_from(phi_T, 13, "phi_T > 0")
    assert sp.simplify(phi_S + phi_T + 1 - (Cmax + k - 2) * d_def) == 0
    n0 = Cmax + k - 2
    assert sp.simplify((n0 + 1) - Cmax - (p - 3) / 2) == 0
    return True


# =============================================================================
# 4. RED-BEAM CALIBRATION (7 PLANTED ERRORS / HYPOTHESIS DROPS)
# =============================================================================

def red_beam_calibration():
    out = []

    # M1: break Bezout kd - mA = 1 (shift d -> 564 at r=1)
    r1 = raw_invariants([0, 125, 350, 564])
    assert r1['gap'] != 1 or (r1['phi_S'] + r1['phi_T'] + 1) % 564 != 0
    out.append(f"M1(kd-mA!=1,d=564): rejected gap={r1['gap']}, mod={(r1['phi_S']+r1['phi_T']+1)%564}")

    # M2: break (MON) while Bezout still holds: p=11,q=32,K=13,d=647,m=14>K
    assert 5 * 647 - 14 * 231 == 1
    r2 = raw_invariants([0, 154, 448, 647])
    assert (not r2['cm']) or r2['gap'] != 4
    out.append(f"M2(MON broken,d=647): rejected CM={r2['cm']}, a1={r2['a_1']}, gap={r2['gap']}")

    # M3: perturb qm -> qm + 1 at r=1
    r3 = raw_invariants([0, 125, 351, 563])
    assert r3['gap'] != 1
    out.append(f"M3(qm+1,r=1): rejected gap={r3['gap']}")

    # M4: even p = 14 -> k = (p-1)/2 is not an integer
    p_even = 14
    k_even = (p_even - 1) / 2
    assert k_even != int(k_even)
    out.append(f"M4(even p=14): rejected k={k_even}")

    # M5: wrong gap claim 3 on valid r=2
    P = family_params(2)
    r5 = raw_invariants([0, P['p']*P['m'], P['q']*P['m'], P['d']])
    assert r5['gap'] == 2 and r5['gap'] != 3
    out.append(f"M5(wrong gap 3 on r=2): rejected actual gap={r5['gap']}")

    # M6: boundary d - qm = 1 -> Theta = N, phi_T = -1, M=0, gap=0
    r6 = raw_invariants([0, 3, 9, 10])
    assert r6['phi_T'] == -1 and r6['M'] == 0 and r6['gap'] == 0
    out.append(f"M6(d-qm=1 boundary): rejected phi_T={r6['phi_T']}, M={r6['M']}, gap={r6['gap']}")

    # M7: non-CM Example F S={0,3,24,28}
    r7 = raw_invariants([0, 3, 24, 28])
    assert (not r7['cm']) and r7['a_1'] == 10 and r7['r_J'] == 9
    assert r7['reg_F'] == 11 and r7['reg_R'] == 11
    out.append(f"M7(non-CM Example F): rejected CM={r7['cm']}, a1={r7['a_1']}, rJ={r7['r_J']}, regF={r7['reg_F']}, regR={r7['reg_R']}")

    return out


def main():
    t0 = time.time()
    print("== 1. Raw-definition positive controls (zero lemmas) ==")
    D1 = raw_invariants([0, 70, 180, 257])
    assert D1['cm'] and D1['reg_F'] == 26 and D1['reg_R'] == 28 and D1['gap'] == 2 and D1['M'] == 27
    print(f"Example D(i): CM={D1['cm']} rJ={D1['r_J']} regF={D1['reg_F']} regR={D1['reg_R']} M={D1['M']} gap={D1['gap']} [OK]")
    D2 = raw_invariants([0, 400, 1150, 1293])
    assert D2['cm'] and D2['reg_F'] == 72 and D2['reg_R'] == 75 and D2['gap'] == 3 and D2['M'] == 74
    print(f"Example D(ii): CM={D2['cm']} rJ={D2['r_J']} regF={D2['reg_F']} regR={D2['reg_R']} M={D2['M']} gap={D2['gap']} [OK]")
    E3 = raw_invariants([0, 65, 182, 227])
    assert E3['cm'] and E3['reg_F'] == 25 and E3['reg_R'] == 26 and E3['gap'] == 1 and E3['M'] == 25
    print(f"Theorem E (j=3): CM={E3['cm']} rJ={E3['r_J']} regF={E3['reg_F']} regR={E3['reg_R']} M={E3['M']} gap={E3['gap']} [OK]")
    R0 = raw_invariants([0, 1, 2])
    assert R0['cm'] and R0['reg_F'] == R0['reg_R'] == 1 and R0['M'] == 0 and R0['gap'] == 0
    assert R0['a_2'] == -1 and R0['phi_S'] == -1 and R0['phi_T'] == -1
    print(f"r=0 S={{0,1,2}}: CM={R0['cm']} a2={R0['a_2']} regF={R0['reg_F']} regR={R0['reg_R']} M={R0['M']} gap={R0['gap']} [OK]")

    print("== 2. Raw-definition zero-lemma brute force on family r=1..5 ==")
    for r in range(1, 6):
        P = family_params(r)
        S = sorted([0, P['p']*P['m'], P['q']*P['m'], P['d']])
        R = raw_invariants(S)
        assert R['cm'] and R['gap'] == r
        assert R['phi_S'] + R['phi_T'] + 1 == (P['K'] + P['q'] - 2 + P['k'] - 2) * P['d']
        u = R['phi_S']
        assert 0 <= u < u + 1 <= R['M'] * P['d']
        print(f"r={r}: d={P['d']} CM={R['cm']} rJ={R['r_J']} a2={R['a_2']} regF={R['reg_F']} M={R['M']} regR={R['reg_R']} gap={R['gap']} witness=[{u},{u+1}] [OK]")

    print("== 3. Exhaustive Q + Apery verification for r=1..20 ==")
    for r in range(1, 21):
        res = verify_family_deep(r)
        msg = f"r={r}: d={res['d']} |Q|=d Cmax={res['Cmax']} n0={res['n0']} phiS={res['phi_S']} phiT={res['phi_T']} gap={r}"
        if res['min_small_margin'] is not None:
            msg += f" minmargin={res['min_small_margin']}"
        print(msg + " [OK]")

    print("== 4. Exact SymPy symbolic verification for all r >= 5 ==")
    symbolic_proof_all_r_ge_5()
    print("All polynomial identities, Bezout, integrality, positivity, (4), (6) upper+lower, phi sum, gap=(p-3)/2 [OK]")

    print("== 5. Red-Beam planted-error calibration (7 mutations) ==")
    for line in red_beam_calibration():
        print(line + " [OK]")

    print(f"ALL CHECKS PASS in {time.time()-t0:.2f}s")
    assert symbolic_proof_all_r_ge_5()


if __name__ == "__main__":
    main()
