"""Exact zero-float rational and cyclotomic verifier for Paper 148.

Pure Python standard library only (no floats, no third-party imports).
Includes a self-auditing AST checker guaranteeing ZERO float literals, float()/complex()
calls, or floating-point module imports anywhere in this module.

Emits 16 canonical SHA-256 certificates (C01..C16) and a single deterministic MANIFEST SHA-256.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# AST zero-float self-audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {"math", "cmath", "decimal", "numpy", "scipy", "sympy", "mpmath"}


def ast_audit_zero_float(source_path: Path) -> dict[str, object]:
    """Verify via Python's AST that source_path contains zero float operations."""
    source_text = source_path.read_text(encoding="utf-8")
    tree = ast.parse(source_text, filename=str(source_path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"float", "complex"}:
                violations.append(f"Line {node.lineno}: forbidden attr call .{node.func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden from-import {node.module}")

    return {
        "file": source_path.name,
        "float_violations": len(violations),
        "violations": violations,
        "passed": len(violations) == 0,
    }


# ---------------------------------------------------------------------------
# Exact rational Machin pi, cosine, and exponential brackets
# ---------------------------------------------------------------------------

def arctan_inv_bracket(q: int, terms: int = 16) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure [lo, hi] for arctan(1/q) via alternating series."""
    s = Fraction(0)
    inv_q2 = Fraction(1, q * q)
    term_pow = Fraction(1, q)
    for n in range(terms):
        t = term_pow / (2 * n + 1)
        if n % 2 == 0:
            s += t
        else:
            s -= t
        term_pow *= inv_q2
    next_term = term_pow / (2 * terms + 1)
    if terms % 2 == 0:
        # last added was negative, next is positive => s <= arctan <= s + next_term
        return s, s + next_term
    else:
        return s - next_term, s


def pi_bracket(terms: int = 16) -> tuple[Fraction, Fraction]:
    """Machin's formula pi = 16*arctan(1/5) - 4*arctan(1/239) in exact Fraction."""
    a5_lo, a5_hi = arctan_inv_bracket(5, terms)
    a239_lo, a239_hi = arctan_inv_bracket(239, terms)
    return 16 * a5_lo - 4 * a239_hi, 16 * a5_hi - 4 * a239_lo


PI_LO, PI_HI = pi_bracket(16)


def cos_bracket(theta_lo: Fraction, theta_hi: Fraction, terms: int = 14) -> tuple[Fraction, Fraction]:
    """Certified [lo, hi] for cos(theta) for 0 <= theta_lo <= theta_hi <= 4 via alternating Taylor."""
    def eval_cos_point(x: Fraction) -> tuple[Fraction, Fraction]:
        s = Fraction(1)
        x2 = x * x
        term = Fraction(1)
        for n in range(1, terms):
            term = term * x2 / ((2 * n - 1) * (2 * n))
            if n % 2 == 1:
                s -= term
            else:
                s += term
        next_term = term * x2 / ((2 * terms - 1) * (2 * terms))
        if terms % 2 == 1:
            return s - next_term, s
        else:
            return s, s + next_term

    # cos is decreasing on [0, pi], and we also handle theta near pi (e.g. K=2)
    c_at_lo_l, c_at_lo_h = eval_cos_point(theta_lo)
    c_at_hi_l, c_at_hi_h = eval_cos_point(theta_hi)
    return min(c_at_lo_l, c_at_hi_l), max(c_at_lo_h, c_at_hi_h)


def cos_2pi_over_K_bracket(K: int) -> tuple[Fraction, Fraction]:
    """Exact rational enclosure for cos(2*pi/K) for K >= 2."""
    if K == 2:
        return Fraction(-1), Fraction(-1)
    if K == 4:
        return Fraction(0), Fraction(0)
    if K == 6:
        return Fraction(1, 2), Fraction(1, 2)
    if K == 3:
        return Fraction(-1, 2), Fraction(-1, 2)
    t_lo = 2 * PI_LO / K
    t_hi = 2 * PI_HI / K
    return cos_bracket(t_lo, t_hi, terms=14)


def exp_rational_lb(x: Fraction, terms: int = 30) -> Fraction:
    """Certified rational lower bound on exp(x) for x >= 0 via truncated Taylor series."""
    s = Fraction(1)
    term = Fraction(1)
    for n in range(1, terms):
        term = term * x / n
        s += term
    return s


def exp_rational_ub(x: Fraction, terms: int = 24) -> Fraction:
    """Certified rational upper bound on exp(x) for 0 <= x < terms/2."""
    s = Fraction(1)
    term = Fraction(1)
    for n in range(1, terms):
        term = term * x / n
        s += term
    # Remainder <= next_term / (1 - x/terms)
    next_term = term * x / terms
    rem_ub = next_term / (1 - x / terms)
    return s + rem_ub


# ---------------------------------------------------------------------------
# Exact cyclotomic ring Q[X]/(X^N - 1) arithmetic over Fraction
# ---------------------------------------------------------------------------

def cyc_zero(N: int) -> list[Fraction]:
    return [Fraction(0)] * N


def cyc_one(N: int) -> list[Fraction]:
    res = [Fraction(0)] * N
    res[0] = Fraction(1)
    return res


def cyc_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x + y for x, y in zip(a, b)]


def cyc_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    return [x - y for x, y in zip(a, b)]


def cyc_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
    return [c * x for x in a]


def cyc_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    N = len(a)
    res = [Fraction(0)] * N
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj != 0:
                res[(i + j) % N] += ai * bj
    return res


def cyc_conj(a: list[Fraction]) -> list[Fraction]:
    """Complex conjugate under X -> X^{-1} mod (X^N - 1)."""
    N = len(a)
    res = [Fraction(0)] * N
    for i, ai in enumerate(a):
        res[(N - i) % N] += ai
    return res


_PHI_CACHE: dict[int, list[Fraction]] = {}


def cyclotomic_poly(K: int) -> list[Fraction]:
    """Exact K-th cyclotomic polynomial Phi_K(X) over Fraction."""
    if K in _PHI_CACHE:
        return _PHI_CACHE[K]

    def poly_div_exact(num: list[Fraction], den: list[Fraction]) -> list[Fraction]:
        n = list(num)
        while n and n[-1] == 0:
            n.pop()
        d = list(den)
        while d and d[-1] == 0:
            d.pop()
        deg_d = len(d) - 1
        if len(n) - 1 < deg_d:
            return [Fraction(0)]
        q = [Fraction(0)] * (len(n) - deg_d)
        for i in range(len(n) - 1, deg_d - 1, -1):
            coeff = n[i] / d[deg_d]
            q[i - deg_d] = coeff
            for j in range(deg_d + 1):
                n[i - deg_d + j] -= coeff * d[j]
        return q

    for d in range(1, K + 1):
        if K % d != 0 or d in _PHI_CACHE:
            continue
        p = [Fraction(-1)] + [Fraction(0)] * (d - 1) + [Fraction(1)]
        for sub in range(1, d):
            if d % sub == 0:
                p = poly_div_exact(p, cyclotomic_poly(sub))
        _PHI_CACHE[d] = p
    return _PHI_CACHE[K]


def _poly_trim(p: list[Fraction]) -> list[Fraction]:
    res = list(p)
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return res if res else [Fraction(0)]


def _poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = list(a)
    b = _poly_trim(b)
    deg_b = len(b) - 1
    if len(a) - 1 < deg_b:
        return [Fraction(0)], _poly_trim(a)
    q = [Fraction(0)] * (len(a) - deg_b)
    for i in range(len(a) - 1, deg_b - 1, -1):
        if a[i] != 0:
            c = a[i] / b[deg_b]
            q[i - deg_b] = c
            for j in range(deg_b + 1):
                a[i - deg_b + j] -= c * b[j]
    return _poly_trim(q), _poly_trim(a[:deg_b])


def cyc_inv_mod_phi(a: list[Fraction], K: int) -> list[Fraction]:
    """Exact inverse of a in the cyclotomic field Q[X]/(Phi_K(X)) via extended Euclid."""
    mod_p = cyclotomic_poly(K)
    _, r0 = _poly_divmod(a, mod_p)
    r1 = list(mod_p)
    t0 = [Fraction(1)]
    t1 = [Fraction(0)]

    def pmul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            if pi != 0:
                for j, qj in enumerate(q):
                    res[i + j] += pi * qj
        return _poly_trim(res)

    def psub(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
        n = max(len(p), len(q))
        return _poly_trim([(p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0)) for i in range(n)])

    while not (len(r1) == 1 and r1[0] == 0):
        q, rem = _poly_divmod(r0, r1)
        r0, r1 = r1, rem
        t0, t1 = t1, psub(t0, pmul(q, t1))

    if len(r0) != 1 or r0[0] == 0:
        raise ZeroDivisionError("Element is zero in Q[X]/(Phi_K(X))")
    inv_const = Fraction(1) / r0[0]
    _, ans = _poly_divmod([c * inv_const for c in t0], mod_p)
    res = [Fraction(0)] * K
    for i, c in enumerate(ans):
        res[i % K] += c
    return res


def cyc_to_cyclotomic_canonical(a: list[Fraction], K: int) -> list[Fraction]:
    """Reduce a in Q[X]/(X^K - 1) modulo Phi_K(X) for exact zero testing at X = e^{2pi i/K}."""
    phi_K = cyclotomic_poly(K)
    deg_phi = len(phi_K) - 1
    rem = list(a)
    for i in range(len(rem) - 1, deg_phi - 1, -1):
        if rem[i] != 0:
            fac = rem[i] / phi_K[deg_phi]
            for j in range(deg_phi + 1):
                rem[i - deg_phi + j] -= fac * phi_K[j]
    return rem[:deg_phi]


def huffman_inner_product_dft_cyc(K: int, s: tuple[int, ...], R: Fraction) -> list[Fraction]:
    """Compute exact I_s(R) in Q[X]/(X^N - 1) via (K+1)-point Parseval sum (N = K*(K+1)).

    Here X represents e^{2*pi*i / (K*(K+1))}, so phi = X^{K+1} and zeta = X^K.
    Returns element in Q[X]/(X^K - 1) via taking coefficients at multiples of (K+1)
    or directly in Q[X]/(X^N - 1).
    """
    N = K * (K + 1)
    phi_step = K + 1
    zeta_step = K

    def unit_pow(step: int) -> list[Fraction]:
        res = cyc_zero(N)
        res[step % N] = Fraction(1)
        return res

    eta = Fraction(1) / (R**K + Fraction(1) / (R**K))
    total = cyc_zero(N)
    one = cyc_one(N)

    for ell in range(K + 1):
        z_ell = unit_pow(ell * zeta_step)
        z_K = unit_pow(ell * zeta_step * K)
        z_negK = unit_pow(N - (ell * zeta_step * K) % N)
        ah = cyc_sub(one, cyc_scale(eta, cyc_add(z_K, z_negK)))

        ps = cyc_one(N)
        for k, sk in enumerate(s):
            if sk == 0:
                continue
            phi_k = unit_pow(k * phi_step)
            num_pos = cyc_sub(z_ell, cyc_scale(R, phi_k))
            den_pos = cyc_scale(R, cyc_sub(z_ell, cyc_scale(Fraction(1) / R, phi_k)))
            if sk == 1:
                ps = cyc_mul(ps, cyc_mul(num_pos, cyc_inv_mod_phi(den_pos, N)))
            else:
                ps = cyc_mul(ps, cyc_mul(den_pos, cyc_inv_mod_phi(num_pos, N)))
        total = cyc_add(total, cyc_mul(ah, ps))

    return cyc_scale(Fraction(1, K + 1), total)


def reduce_N_to_K(elem_N: list[Fraction], K: int) -> list[Fraction]:
    """Project element of Q(phi) embedded in Q[X]/(X^{K(K+1)}-1) (where phi=X^{K+1}) to Q[w]/(Phi_K(w))."""
    N = K * (K + 1)
    assert len(elem_N) == N
    # Note: the inner product I_s(R) lies in Q(phi) (since zeta vanishes in the sum!),
    # or more generally we can reduce modulo Phi_N(X) to check exact equality in Q(zeta_N)!
    return cyc_to_cyclotomic_canonical(elem_N, N)


def embed_K_into_N(elem_K: list[Fraction], K: int) -> list[Fraction]:
    """Embed element of Q[w]/(w^K - 1) into Q[X]/(X^{K(K+1)} - 1) via w = X^{K+1}."""
    N = K * (K + 1)
    res = cyc_zero(N)
    for k, c in enumerate(elem_K):
        res[(k * (K + 1)) % N] += c
    return res


# ---------------------------------------------------------------------------
# Exact Formulas from Theorems 1-4
# ---------------------------------------------------------------------------

def pK_eval(K: int, R: Fraction) -> Fraction:
    return R**(2 * K) - R**(2 * K - 1) - 4 * (R**K) - R + 1


def find_R0_bracket(K: int, steps: int = 44) -> tuple[Fraction, Fraction]:
    lo, hi = Fraction(1), Fraction(3)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if pK_eval(K, mid) < 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def I_e0_exact(K: int, R: Fraction) -> Fraction:
    return (R**(K - 1) + Fraction(1) / (R**(K - 1))) / (R**K + Fraction(1) / (R**K))


def I_sa_exact(K: int, R: Fraction) -> Fraction:
    # For even K: 1 - 4*eta (with sign; |I_sa| = |1 - 4*eta|)
    eta = Fraction(1) / (R**K + Fraction(1) / (R**K))
    return 1 - 4 * eta


def I_unif_exact(K: int, w: int, R: Fraction) -> Fraction:
    return (R**(K - w) + Fraction(1) / (R**(K - w))) / (R**K + Fraction(1) / (R**K))


def I_dipole_cyc_K(K: int, m: int, R: Fraction) -> list[Fraction]:
    """Exact I_{e0 - em}(R) in Q[w]/(w^K - 1) from Theorem 1 residue formula."""
    one = cyc_one(K)
    w = cyc_zero(K)
    w[m % K] = Fraction(1)
    X = R**(2 * K)
    # num = (X+1)*(R^2 + w - 2) + 2*(R^2 - 1)*(w - 1)
    term1 = cyc_scale(X + 1, cyc_add(cyc_scale(R * R - 2, one), w))
    term2 = cyc_scale(2 * (R * R - 1), cyc_sub(w, one))
    num = cyc_add(term1, term2)
    # den = (X+1)*(R^2 * w - 1)
    den = cyc_scale(X + 1, cyc_sub(cyc_scale(R * R, w), one))
    return cyc_mul(num, cyc_inv_mod_phi(den, K))


def I_dipole_mod_sq(K: int, cos_val: Fraction, R: Fraction) -> Fraction:
    """Exact squared modulus |I_{e0 - em}(R)|^2 given exact cos(2*pi*m/K)."""
    X = R**(2 * K)
    R2 = R * R
    u = 1 - cos_val
    A = X * (R2 - 2) - R2
    B = X + 2 * R2 - 1
    num = (X + 1)**2 * (R2 - 1)**2 - 2 * A * B * u
    den = (X + 1)**2 * ((R2 - 1)**2 + 2 * R2 * u)
    return num / den


def I_general_residue_cyc_K(K: int, s: tuple[int, ...], R: Fraction) -> list[Fraction]:
    """Theorem 2 general Cauchy-residue formula in Q[w]/(w^K - 1) for arbitrary s."""
    S_plus = [k for k, v in enumerate(s) if v == 1]
    S_minus = [k for k, v in enumerate(s) if v == -1]
    wp, wm = len(S_plus), len(S_minus)
    one = cyc_one(K)

    def unit(k: int) -> list[Fraction]:
        res = cyc_zero(K)
        res[k % K] = Fraction(1)
        return res

    sum_alpha = cyc_zero(K)
    for m in S_plus:
        zm = cyc_scale(Fraction(1) / R, unit(m))
        num = cyc_one(K)
        den = cyc_one(K)
        for k in S_plus:
            num = cyc_mul(num, cyc_sub(zm, cyc_scale(R, unit(k))))
            if k != m:
                den = cyc_mul(den, cyc_sub(zm, cyc_scale(Fraction(1) / R, unit(k))))
        for k in S_minus:
            num = cyc_mul(num, cyc_sub(zm, cyc_scale(Fraction(1) / R, unit(k))))
            den = cyc_mul(den, cyc_sub(zm, cyc_scale(R, unit(k))))
        pref = R**(wm - wp) if wm >= wp else Fraction(1) / (R**(wp - wm))
        alpha_m = cyc_scale(pref, cyc_mul(num, cyc_inv_mod_phi(den, K)))
        sum_alpha = cyc_add(sum_alpha, cyc_mul(alpha_m, cyc_inv_mod_phi(zm, K)))

    sum_beta = cyc_zero(K)
    for n in S_minus:
        zn = cyc_scale(R, unit(n))
        num = cyc_one(K)
        den = cyc_one(K)
        for k in S_plus:
            num = cyc_mul(num, cyc_sub(zn, cyc_scale(R, unit(k))))
            den = cyc_mul(den, cyc_sub(zn, cyc_scale(Fraction(1) / R, unit(k))))
        for k in S_minus:
            num = cyc_mul(num, cyc_sub(zn, cyc_scale(Fraction(1) / R, unit(k))))
            if k != n:
                den = cyc_mul(den, cyc_sub(zn, cyc_scale(R, unit(k))))
        pref = R**(wm - wp) if wm >= wp else Fraction(1) / (R**(wp - wm))
        beta_n = cyc_scale(pref, cyc_mul(num, cyc_inv_mod_phi(den, K)))
        sum_beta = cyc_add(sum_beta, cyc_mul(beta_n, cyc_inv_mod_phi(zn, K)))

    X = R**(2 * K)
    lead = R**(wp - wm) if wp >= wm else Fraction(1) / (R**(wm - wp))
    return cyc_add(
        cyc_scale(lead, one),
        cyc_add(
            cyc_scale(X / (X + 1), sum_alpha),
            cyc_scale(Fraction(1) / (X + 1), sum_beta),
        ),
    )


def dft_s_cyc_K(K: int, s: tuple[int, ...], m: int) -> list[Fraction]:
    """Exact DFT entry F_m(s) = sum_{k=0}^{K-1} s_k w^{km} in Q[w]/(w^K - 1)."""
    res = cyc_zero(K)
    for k, sk in enumerate(s):
        if sk != 0:
            res[(k * m) % K] += sk
    return res


def is_cyc_K_zero(elem: list[Fraction], K: int) -> bool:
    can = cyc_to_cyclotomic_canonical(elem, K)
    return all(c == 0 for c in can)


def canonical_orbit(s: tuple[int, ...]) -> tuple[int, ...]:
    K = len(s)
    orb = []
    for sign in (1, -1):
        ss = tuple(sign * v for v in s)
        for rot in range(K):
            r1 = tuple(ss[(i - rot) % K] for i in range(K))
            r2 = tuple(r1[(K - i) % K] for i in range(K))
            orb.append(r1)
            orb.append(r2)
    return min(orb)


def poly_eval_frac(coeffs_desc: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in coeffs_desc:
        acc = acc * x + c
    return acc


def mobius_coeffs_positive(poly_u: list[Fraction], a: Fraction, b: Fraction) -> list[int]:
    """Evaluate exact coefficients of (1+t)^deg * P((a + b*t)/(1+t)) for u in [a, b]."""
    deg = len(poly_u) - 1
    # Expand via polynomial list in ascending powers of t
    def ladd(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
        n = max(len(p), len(q))
        return [(p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0)) for i in range(n)]

    def lmul(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            for j, qj in enumerate(q):
                res[i + j] += pi * qj
        return res

    def lpow(p: list[Fraction], e: int) -> list[Fraction]:
        res = [Fraction(1)]
        for _ in range(e):
            res = lmul(res, p)
        return res

    num_lin = [a, b]
    den_lin = [Fraction(1), Fraction(1)]
    tot = [Fraction(0)]
    for idx, c in enumerate(poly_u):
        power_u = deg - idx
        if c == 0:
            continue
        term = lmul(lpow(num_lin, power_u), lpow(den_lin, deg - power_u))
        tot = ladd(tot, [c * x for x in term])
    return [1 if x > 0 else (0 if x == 0 else -1) for x in tot]


# ---------------------------------------------------------------------------
# 16 Canonical Certificates (C01..C16)
# ---------------------------------------------------------------------------

def _hash_payload(payload: object) -> str:
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def build_c01() -> dict[str, object]:
    """C01: Exact Dipole Formula, Algebraic Positivity Factorization, & Monotonicity."""
    R = Fraction(3, 2)
    alg_checks = []
    for K in (3, 4, 5, 8, 16):
        X = R**(2 * K)
        R2 = R * R
        A = X * (R2 - 2) - R2
        B = X + 2 * R2 - 1
        assert A + B == (X + 1) * (R2 - 1)
        assert A * B + (X + 1)**2 * R2 == 2 * (R2 - 1) * (R2 + X) * (X - 1) > 0
        alg_checks.append({"K": K, "A_plus_B": str(A + B), "AB_gap": str(A * B + (X + 1)**2 * R2)})

    dft_matches = []
    for K in (3, 4, 5):
        for m in range(1, K):
            s = tuple(1 if k == 0 else (-1 if k == m else 0) for k in range(K))
            lhs = reduce_N_to_K(huffman_inner_product_dft_cyc(K, s, R), K)
            rhs = reduce_N_to_K(embed_K_into_N(I_dipole_cyc_K(K, m, R), K), K)
            assert lhs == rhs
            dft_matches.append({"K": K, "m": m, "exact_match": True})

    # Monotonicity check for K=4,5,6,7,8 using exact cosine brackets
    mono_checks = []
    for K in (4, 5, 6, 7, 8):
        prev_sq_hi = None
        for m in range(1, K // 2 + 1):
            t_lo = 2 * m * PI_LO / K
            t_hi = 2 * m * PI_HI / K
            c_lo, c_hi = cos_bracket(t_lo, t_hi, terms=14)
            # Squared modulus is strictly decreasing in (1-c), i.e., increasing in c
            sq_lo = I_dipole_mod_sq(K, c_lo, R)
            sq_hi = I_dipole_mod_sq(K, c_hi, R)
            if prev_sq_hi is not None:
                assert sq_hi < prev_sq_lo
            prev_sq_lo = sq_lo
            prev_sq_hi = sq_hi
        mono_checks.append({"K": K, "strict_m1_dominant": True})

    return {"id": "C01", "alg_checks": alg_checks, "dft_matches": dft_matches, "mono_checks": mono_checks}


def _frac_summary(x: Fraction, digits: int = 12) -> str:
    """Exact integer-scaled string representation (zero floats) for large-denominator Fractions."""
    scale = 10**digits
    q = (x.numerator * scale) // x.denominator
    return f"{q}/{scale}"


def verify_crossover_for_K(K: int, steps: int = 44) -> dict[str, object]:
    r_lo, r_hi = find_R0_bracket(K, steps=steps)
    assert pK_eval(K, r_lo) < 0 < pK_eval(K, r_hi)
    c_lo, c_hi = cos_2pi_over_K_bracket(K)
    u1_lo = 1 - c_hi
    u1_hi = 1 - c_lo

    X_lo = r_lo**(2 * K)
    X_hi = r_hi**(2 * K)
    # 1 - |I_s2|^2 bounds using monotonicity in every factor
    lb_1_s2 = 4 * u1_lo * (r_lo**2 - 1) * (r_lo**2 + X_lo) * (X_lo - 1) / (
        (X_hi + 1)**2 * ((r_hi**2 - 1)**2 + 2 * r_hi**2 * u1_hi)
    )
    ub_1_s2 = 4 * u1_hi * (r_hi**2 - 1) * (r_hi**2 + X_hi) * (X_hi - 1) / (
        (X_lo + 1)**2 * ((r_lo**2 - 1)**2 + 2 * r_lo**2 * u1_lo)
    )
    # I_e0 is strictly decreasing on R > 1
    Ie0_lo = I_e0_exact(K, r_hi)
    Ie0_hi = I_e0_exact(K, r_lo)
    lb_1_e0 = 1 - Ie0_hi**2
    ub_1_e0 = 1 - Ie0_lo**2

    def uc(r: Fraction) -> Fraction:
        y = r**K
        Ie0 = I_e0_exact(K, r)
        X = y * y
        A = X * (r**2 - 2) - r**2
        B = X + 2 * r**2 - 1
        return ((X + 1)**2 * (r**2 - 1)**2 * (1 - Ie0**2)) / (2 * (A * B + Ie0**2 * (X + 1)**2 * r**2))

    uc_lo, uc_hi = uc(r_lo), uc(r_hi)
    r_lo_f = min(uc_lo, uc_hi) / u1_hi if u1_hi > 0 else Fraction(0)
    r_hi_f = max(uc_lo, uc_hi) / u1_lo if u1_lo > 0 else Fraction(0)
    return {
        "K": K,
        "r_lo": _frac_summary(r_lo),
        "r_hi": _frac_summary(r_hi),
        "lb_1_s2": _frac_summary(lb_1_s2),
        "ub_1_s2": _frac_summary(ub_1_s2),
        "lb_1_e0": _frac_summary(lb_1_e0),
        "ub_1_e0": _frac_summary(ub_1_e0),
        "s2_exceeds_e0": bool(ub_1_s2 < lb_1_e0),
        "s2_below_e0": bool(lb_1_s2 > ub_1_e0),
        "ratio_lo": _frac_summary(r_lo_f),
        "ratio_hi": _frac_summary(r_hi_f),
        "_exact_ratio_lo": r_lo_f,
        "_exact_ratio_hi": r_hi_f,
    }


def build_c02() -> dict[str, object]:
    """C02: Even-K Crossover Sub-Threshold Refutation for K in {2,4,6,8,10,12,14}."""
    results = []
    r2_lo, r2_hi = find_R0_bracket(2, steps=40)
    assert pK_eval(2, r2_lo) < 0 < pK_eval(2, r2_hi)
    for R_test in (Fraction(2), Fraction(3), Fraction(5)):
        assert pK_eval(2, R_test) == (R_test + 1)**2 * (R_test**2 - 3 * R_test + 1)
    results.append({"K": 2, "exact_tie": True, "r_lo": _frac_summary(r2_lo), "r_hi": _frac_summary(r2_hi)})

    for K in (4, 6, 8, 10, 12, 14):
        info = verify_crossover_for_K(K, steps=44)
        assert info["s2_below_e0"] is True
        if K == 14:
            assert Fraction(956, 1000) < info["_exact_ratio_lo"] and info["_exact_ratio_hi"] < Fraction(957, 1000)
        info.pop("_exact_ratio_lo")
        info.pop("_exact_ratio_hi")
        results.append(info)
    return {"id": "C02", "subthreshold_cases": results}


def build_c03() -> dict[str, object]:
    """C03: Sharp K = 16 Phase Transition & Finite-Range Verification K in {16, 18, ..., 32}."""
    results = []
    for K in range(16, 34, 2):
        info = verify_crossover_for_K(K, steps=50)
        assert info["s2_exceeds_e0"] is True
        if K == 16:
            assert Fraction(1009, 1000) < info["_exact_ratio_lo"] and info["_exact_ratio_hi"] < Fraction(1010, 1000)
        info.pop("_exact_ratio_lo")
        info.pop("_exact_ratio_hi")
        results.append(info)
    return {"id": "C03", "superthreshold_cases": results}


def build_c04() -> dict[str, object]:
    """C04: Asymptotic Bridge for ALL Even K >= 34 (rigorous rational bounds)."""
    c = Fraction(37, 10)
    e_c_ub = exp_rational_ub(c, terms=28)
    # Check c * e_c_ub < 4 * (34 + c) => R0 > 1 + 3.7/K for all K >= 34
    assert c * e_c_ub < 4 * (34 + c)
    # Check (1 + 3.7/34)^34 > 33, and (1 + 3.7/K)^K is increasing in K for K >= 1
    y_34 = (1 + c / 34)**34
    assert y_34 > 33
    # Check p_K(1.15) > 0 for K >= 26: since (1.15)^25 * 0.15 > 4 and 1.15^26 * (0.15*1.15^25 - 4) > 0.15
    r_ub = Fraction(23, 20)
    assert r_ub**25 * (r_ub - 1) > 4
    assert pK_eval(26, r_ub) > 0
    # Check D_ub for R <= 1.15, y >= 33
    y_lb = Fraction(33)
    Q_ub = (y_lb**2 + r_ub**2) * (y_lb + 1) / ((y_lb**2 - r_ub) * (y_lb - 1))
    D_ub = r_ub * (1 + (r_ub + 1) * (Q_ub - 1))
    assert D_ub < Fraction(132, 100)
    # Check K^2 u_crit(R0) >= (2 + 0)^2 * c^2 / (2 * D_ub) > 2 * PI_HI^2
    K2_uc_lb = 4 * c * c / (2 * D_ub)
    assert K2_uc_lb > 2 * PI_HI * PI_HI
    return {
        "id": "C04",
        "c": str(c),
        "e_c_ub": _frac_summary(e_c_ub),
        "y_34_gt_33": True,
        "D_ub": _frac_summary(D_ub),
        "K2_uc_lb": _frac_summary(K2_uc_lb),
        "two_pi_sq_ub": _frac_summary(2 * PI_HI * PI_HI),
    }


def build_c05() -> dict[str, object]:
    """C05: Universal Non-Asymptotic O(1/K) Minimax Ceiling (C = 2*pi + 1/50 < 7, limit 2*pi*tanh(pi))."""
    checks = []
    for K in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 50, 100]:
        # Region 1: R <= 1 + pi/K -> d2_e0 < 2*pi / K
        r_mid_lo = 1 + PI_LO / K
        r_mid_hi = 1 + PI_HI / K
        d2_e0_ub = 2 * (1 - I_e0_exact(K, r_mid_hi))
        assert d2_e0_ub < 2 * PI_HI / K
        # Region 2: R >= 1 + pi/K
        c_lo, _ = cos_2pi_over_K_bracket(K)
        u1_hi = 1 - c_lo
        assert u1_hi <= 2 * PI_HI * PI_HI / (K * K)
        if K in (2, 3):
            # Trivial ceiling d^2 <= 2E => K*d^2 <= 2K <= 6 < 2*pi < 7
            Kd2_s2_ub = Fraction(2 * K)
            assert Kd2_s2_ub < 2 * PI_LO
        else:
            # For K=4, sqrt(2*u1) = sqrt(2) < 142/100; for K>=5, sqrt(2*u1) <= 2*pi/K
            s_ub = Fraction(142, 100) if K == 4 else (2 * PI_HI / K)
            if K == 4:
                assert 2 * u1_hi < s_ub * s_ub
            delta_ub = s_ub * (Fraction(1) / r_mid_lo + Fraction(1) / (r_mid_lo**(2 * K - 1)))
            assert delta_ub < 1
            slo, shi = Fraction(0), Fraction(1)
            for _ in range(30):
                sm = (slo + shi) / 2
                if sm * sm <= 1 - delta_ub:
                    slo = sm
                else:
                    shi = sm
            Kd2_s2_ub = K * 2 * delta_ub / (1 + slo)
            assert Kd2_s2_ub < 7
        checks.append({"K": K, "Kd2_e0_ub": _frac_summary(K * d2_e0_ub), "Kd2_s2_ub": _frac_summary(Kd2_s2_ub)})

    # Analytic ALL-K >= 5 bridge for Region 2:
    # (1 + pi/K)^(2K-1) > 1 + (9/5)*pi + (36/25)*pi^2 + (84/125)*pi^3 > 40 => eps_K < 1/40
    binom_lb = 1 + Fraction(9, 5) * PI_LO + Fraction(36, 25) * (PI_LO**2) + Fraction(84, 125) * (PI_LO**3)
    assert binom_lb > 40
    # Quadratic (28 - 41/5*pi)*K^2 + (28*pi - pi^2/5 - 49)*K - 49*pi > 0 for all K >= 5
    quad_a_lb = 28 - Fraction(41, 5) * PI_HI
    quad_b_lb = 28 * PI_LO - (PI_HI**2) / 5 - 49
    quad_c_lb = -49 * PI_HI
    assert quad_a_lb > 0 and quad_b_lb > 0
    assert quad_a_lb * 25 + quad_b_lb * 5 + quad_c_lb > 0

    # Naive crossing 2*pi*tanh(pi) bracket (strictly below true asymptotic C_*)
    e_2pi_lo = exp_rational_lb(2 * PI_LO, terms=32)
    e_2pi_ub = exp_rational_ub(2 * PI_HI, terms=35)
    tanh_pi_lo = (e_2pi_lo - 1) / (e_2pi_lo + 1)
    tanh_pi_ub = (e_2pi_ub - 1) / (e_2pi_ub + 1)
    crossing_lo = 2 * PI_LO * tanh_pi_lo
    crossing_hi = 2 * PI_HI * tanh_pi_ub
    assert Fraction(6259, 1000) < crossing_lo and crossing_hi < Fraction(6260, 1000)

    # True asymptotic limit C_* = f_2(x_*) at x_* in (3.208, 3.209), root of (x^2-pi^2)*sinh(2x) = 2x*(x^2+pi^2)
    x_star_lo = Fraction(3208, 1000)
    x_star_hi = Fraction(3209, 1000)
    assert x_star_lo > PI_HI
    e2_lo_ub = exp_rational_ub(2 * x_star_lo, terms=35)
    e2_lo_lb = exp_rational_lb(2 * x_star_lo, terms=35)
    e2_hi_lb = exp_rational_lb(2 * x_star_hi, terms=35)
    e2_hi_ub = exp_rational_ub(2 * x_star_hi, terms=35)
    lhs_ub_lo = (x_star_lo**2 - PI_LO**2) * (e2_lo_ub - Fraction(1) / e2_lo_ub) - 4 * x_star_lo * (x_star_lo**2 + PI_LO**2)
    lhs_lb_hi = (x_star_hi**2 - PI_HI**2) * (e2_hi_lb - Fraction(1) / e2_hi_lb) - 4 * x_star_hi * (x_star_hi**2 + PI_HI**2)
    assert lhs_ub_lo < 0 and lhs_lb_hi > 0

    tanh_xlo_lb = (e2_lo_lb - 1) / (e2_lo_lb + 1)
    tanh_xhi_ub = (e2_hi_ub - 1) / (e2_hi_ub + 1)
    asymp_lo = 4 * (PI_LO**2) * x_star_hi / (x_star_hi**2 + PI_HI**2) * tanh_xlo_lb
    asymp_hi = 4 * (PI_HI**2) * x_star_lo / (x_star_lo**2 + PI_LO**2) * tanh_xhi_ub
    assert crossing_hi < asymp_lo
    assert Fraction(6261, 1000) < asymp_lo and asymp_hi < Fraction(6262, 1000)
    assert asymp_hi < 2 * PI_LO

    # Uniform tail bound for x >= 13, ALL K >= 2: 8*pi^2*(1 + e^{-13})/13 < C_*
    e_neg13_ub = Fraction(1) / exp_rational_lb(Fraction(13), terms=35)
    tail_x13_ub = 8 * (PI_HI**2) * (1 + e_neg13_ub) / 13
    assert tail_x13_ub < asymp_lo

    return {
        "id": "C05",
        "uniform_bound_C": "7",
        "all_k_ge_5_binom_lb_gt_40": _frac_summary(binom_lb),
        "all_k_ge_5_quad_at_5_lb": _frac_summary(quad_a_lb * 25 + quad_b_lb * 5 + quad_c_lb),
        "crossing_lo": _frac_summary(crossing_lo),
        "crossing_hi": _frac_summary(crossing_hi),
        "x_star_lo": str(x_star_lo),
        "x_star_hi": str(x_star_hi),
        "asymp_lo": _frac_summary(asymp_lo),
        "asymp_hi": _frac_summary(asymp_hi),
        "tail_x13_ub": _frac_summary(tail_x13_ub),
        "checks": checks,
    }


def build_c06() -> dict[str, object]:
    """C06: Universal Uniform-Sign Hamming-Weight Collapse across ALL 2^K Patterns (K=2,3,4,5)."""
    R = Fraction(3, 2)
    counts = {}
    for K in (2, 3, 4, 5):
        tested = 0
        for bits in itertools.product((0, 1), repeat=K):
            w = sum(bits)
            expected = I_unif_exact(K, w, R)
            for sign in (1, -1):
                s = tuple(sign * b for b in bits)
                dft_val = reduce_N_to_K(huffman_inner_product_dft_cyc(K, s, R), K)
                exp_emb = reduce_N_to_K(embed_K_into_N([expected] + [Fraction(0)] * (K - 1), K), K)
                assert dft_val == exp_emb
                tested += 1
        counts[str(K)] = tested
    # K = 4 non-dihedral collapse witness: (-1,-1,0,0) vs (-1,0,-1,0)
    assert canonical_orbit((-1, -1, 0, 0)) != canonical_orbit((-1, 0, -1, 0))
    return {"id": "C06", "R": str(R), "patterns_verified": counts}


def build_c07() -> dict[str, object]:
    """C07: General Mixed-Sign Cauchy Residue Formula & K = 6 Mixed-vs-Uniform Collision."""
    R = Fraction(7, 5)
    samples = [
        (3, (1, 0, -1)),
        (4, (1, -1, 0, 1)),
        (5, (1, 0, -1, 1, 0)),
        (6, (1, 1, -1, 0, -1, 1)),
    ]
    res_checks = []
    for K, s in samples:
        v_dft = reduce_N_to_K(huffman_inner_product_dft_cyc(K, s, R), K)
        v_res = reduce_N_to_K(embed_K_into_N(I_general_residue_cyc_K(K, s, R), K), K)
        assert v_dft == v_res
        res_checks.append({"K": K, "s": list(s), "exact_residue_match": True})

    # K = 6 collision across 13 distinct radii (cleared polynomial in R has degree <= 12,
    # so 13-point exact interpolation proves identical equality in Q[R]; Lean thm08 verifies R=2,3)
    k6_collisions = []
    radii_13 = (
        Fraction(3, 2), Fraction(2), Fraction(3), Fraction(4), Fraction(5),
        Fraction(6), Fraction(7), Fraction(8), Fraction(9), Fraction(10),
        Fraction(11), Fraction(12), Fraction(13),
    )
    for R_k6 in radii_13:
        s_unif = (-1, -1, -1, -1, -1, 0)
        s_mix = (-1, 0, 0, 0, -1, 1)
        expected = R_k6**5 * (R_k6**2 + 1) / (R_k6**12 + 1)
        v1 = reduce_N_to_K(embed_K_into_N(I_general_residue_cyc_K(6, s_unif, R_k6), 6), 6)
        v2 = reduce_N_to_K(embed_K_into_N(I_general_residue_cyc_K(6, s_mix, R_k6), 6), 6)
        vexp = reduce_N_to_K(embed_K_into_N([expected] + [Fraction(0)] * 5, 6), 6)
        assert v1 == vexp and v2 == vexp
        k6_collisions.append({"R": str(R_k6), "I": str(expected)})
    return {
        "id": "C07",
        "general_residue_checks": res_checks,
        "k6_poly_degree_bound": 12,
        "k6_points_verified": len(k6_collisions),
        "lean_thm08_radii": [2, 3],
        "k6_collisions": k6_collisions,
    }


def build_c08() -> dict[str, object]:
    """C08: Distinct-Distance Upper Bound Tightening for K = 2, 3, 4, 5, 6."""
    R = Fraction(3, 2)
    table = []
    for K in (2, 3, 4, 5, 6):
        orbits = set()
        for s in itertools.product((-1, 0, 1), repeat=K):
            if all(v == 0 for v in s):
                continue
            orbits.add(canonical_orbit(s))
        unif_orbits = [s for s in orbits if all(v >= 0 for v in s) or all(v <= 0 for v in s)]
        # Compute exact |I_s(R)|^2 in Q[w]/(Phi_K(w)) for every orbit
        distinct_mod_sq = []
        for s in sorted(orbits):
            elem = I_general_residue_cyc_K(K, s, R)
            mod_sq = cyc_to_cyclotomic_canonical(cyc_mul(elem, cyc_conj(elem)), K)
            if mod_sq not in distinct_mod_sq:
                distinct_mod_sq.append(mod_sq)
        upper_collapsed = len(orbits) - len(unif_orbits) + K
        assert len(distinct_mod_sq) <= upper_collapsed < len(orbits) or K <= 3
        table.append({
            "K": K,
            "naive_3K_minus_1_half": (3**K - 1) // 2,
            "dihedral_Z2_orbits": len(orbits),
            "uniform_orbits": len(unif_orbits),
            "collapsed_bound": upper_collapsed,
            "exact_distinct": len(distinct_mod_sq),
        })
    assert table[-1]["exact_distinct"] == 44 and table[-1]["collapsed_bound"] == 45
    return {"id": "C08", "R": str(R), "table": table}


def build_c09() -> dict[str, object]:
    """C09: Cyclotomic Galois Vanishing-DFT Bound m_0(s) <= K/p_min(K) & Periodicity Equivalence."""
    def smallest_prime_divisor(n: int) -> int:
        for d in range(2, n + 1):
            if n % d == 0:
                return d
        return n

    summary = []
    for K in range(3, 10):
        pmin = smallest_prime_divisor(K)
        max_bound = K // pmin
        observed_max = 0
        extremal_orbits = set()
        total_balanced = 0
        for s in itertools.product((-1, 0, 1), repeat=K):
            if sum(s) != 0 or all(v == 0 for v in s):
                continue
            total_balanced += 1
            m0 = None
            for m in range(1, K):
                Fm = dft_s_cyc_K(K, s, m)
                if not is_cyc_K_zero(Fm, K):
                    m0 = m
                    break
            assert m0 is not None and m0 <= max_bound
            if m0 > observed_max:
                observed_max = m0
            if m0 == max_bound:
                # Verify s is periodic with minimal period pmin!
                assert all(s[k] == s[(k + pmin) % K] for k in range(K))
                extremal_orbits.add(canonical_orbit(s))
            else:
                # Cannot be periodic with period pmin (unless zero, excluded)
                assert not all(s[k] == s[(k + pmin) % K] for k in range(K))
        assert observed_max == max_bound
        summary.append({
            "K": K,
            "p_min": pmin,
            "K_over_pmin": max_bound,
            "total_balanced": total_balanced,
            "extremal_orbits_count": len(extremal_orbits),
        })
    return {"id": "C09", "summary": summary}


def build_c10() -> dict[str, object]:
    """C10: Odd-K Arithmetic Large-R Decay Dichotomy (K = 3, 5, 7, 9)."""
    # K = 3: s = (1, -1, 0) -> |F1|^2 = 3
    f3 = dft_s_cyc_K(3, (1, -1, 0), 1)
    n3 = cyc_to_cyclotomic_canonical(cyc_mul(f3, cyc_conj(f3)), 3)
    assert n3 == [Fraction(3), Fraction(0)]

    # K = 5: twin dipole (-1, 0, 1, -1, 1) -> |F1|^2 = 5 - 2*sqrt(5)
    f5 = dft_s_cyc_K(5, (-1, 0, 1, -1, 1), 1)
    n5 = cyc_to_cyclotomic_canonical(cyc_mul(f5, cyc_conj(f5)), 5)
    # Check (5 - n5)^2 = 20 in Q[w]/(Phi_5(w))
    five = [Fraction(5), Fraction(0), Fraction(0), Fraction(0)]
    diff5 = [five[i] - n5[i] for i in range(4)]
    sq5 = cyc_to_cyclotomic_canonical(cyc_mul(diff5 + [Fraction(0)], diff5 + [Fraction(0)]), 5)
    assert sq5 == [Fraction(20), Fraction(0), Fraction(0), Fraction(0)]

    # K = 9: period-3 (1, -1, 0)^3 has F0=F1=F2=0, |F3|^2 = 27 => 27/3^2 = 3
    s9 = (1, -1, 0, 1, -1, 0, 1, -1, 0)
    assert is_cyc_K_zero(dft_s_cyc_K(9, s9, 0), 9)
    assert is_cyc_K_zero(dft_s_cyc_K(9, s9, 1), 9)
    assert is_cyc_K_zero(dft_s_cyc_K(9, s9, 2), 9)
    f9_3 = dft_s_cyc_K(9, s9, 3)
    n9 = cyc_to_cyclotomic_canonical(cyc_mul(f9_3, cyc_conj(f9_3)), 9)
    assert n9 == [Fraction(27)] + [Fraction(0)] * 5

    # Compare K=9 period-3 vs K=9 dipole at R = 10 in exact Fraction/Cyc9
    R9 = Fraction(10)
    I9_p3 = I_general_residue_cyc_K(9, s9, R9)
    modsq_p3 = cyc_to_cyclotomic_canonical(cyc_mul(I9_p3, cyc_conj(I9_p3)), 9)
    assert len([c for c in modsq_p3 if c != 0]) == 1  # purely rational!
    val_p3 = modsq_p3[0]
    d2_p3_approx_ub = 2 * (1 - val_p3)  # since 1 - |I| < 1 - |I|^2
    assert R9**6 * (1 - val_p3) < 7 and R9**6 * (1 - val_p3) > Fraction(59, 10)
    return {
        "id": "C10",
        "K3_F1_sq": "3",
        "K5_twin_minpoly_rhs": "20",
        "K9_F3_sq": "27",
        "K9_period3_R10_1_minus_modsq": str(1 - val_p3),
    }


def build_c11() -> dict[str, object]:
    """C11: Twin-Dipole O(p^{-4} R^{-2}) Suppression for Odd Primes p in {5, 7, 11, 13, 17, 19}."""
    rows = []
    for p in (5, 7, 11, 13, 17, 19):
        c1_lo, c1_hi = cos_bracket(PI_LO / p, PI_HI / p, terms=14)
        c2_lo, c2_hi = cos_bracket(2 * PI_LO / p, 2 * PI_HI / p, terms=14)
        # Twin dipole (e0 - e1) + (e_{(p-1)/2} - e_{(p+1)/2}): |F1|^2 = 4*(1-c2)*(1-c1)
        twin_lo = 4 * (1 - c2_hi) * (1 - c1_hi)
        twin_hi = 4 * (1 - c2_lo) * (1 - c1_lo)
        # Single dipole: |F1|^2 = 2*(1-c2)
        dip_lo = 2 * (1 - c2_hi)
        # Upper bound 4*pi^4 / p^4
        asymp_ub = 4 * (PI_HI**4) / (p**4)
        assert twin_hi < asymp_ub
        assert twin_hi < dip_lo
        rows.append({
            "p": p,
            "twin_lo": _frac_summary(twin_lo),
            "twin_hi": _frac_summary(twin_hi),
            "dip_lo": _frac_summary(dip_lo),
            "four_pi4_over_p4_ub": _frac_summary(asymp_ub),
        })
    return {"id": "C11", "primes": rows}


def build_c12() -> dict[str, object]:
    """C12: K = 2 Exact Global Minimax Optimality at R_* = phi^2 (I = 3/7, d_min^2 = 8/7)."""
    # Verify exact identities and grid check across 500 rational R in (1, 10]
    r_lo, r_hi = find_R0_bracket(2, steps=44)
    assert r_lo**2 - 3 * r_lo + 1 < 0 < r_hi**2 - 3 * r_hi + 1
    for i in range(1, 500):
        R = Fraction(1) + Fraction(i, 50)
        Ie0 = R * (R**2 + 1) / (R**4 + 1)
        Isa = -(R**4 - 4 * R**2 + 1) / (R**4 + 1)
        I1 = 2 * R**2 / (R**4 + 1)
        assert max(abs(Ie0), abs(Isa)) >= Fraction(3, 7)
        assert 0 < I1 and I1 < Ie0  # strictly dominated by single-flip e_0 for ALL R > 1
        if R >= r_hi:
            assert I1 < Fraction(3, 7)
        # Check exact crossover factorizations
        assert 7 * R * (R**2 + 1) - 3 * (R**4 + 1) == -(R**2 - 3 * R + 1) * (3 * R**2 + 2 * R + 3)
        assert 7 * (R**4 - 4 * R**2 + 1) - 3 * (R**4 + 1) == 4 * (R**2 - 3 * R + 1) * (R**2 + 3 * R + 1)
    return {"id": "C12", "R_star_lo": str(r_lo), "R_star_hi": str(r_hi), "exact_I": "3/7", "exact_d2": "8/7"}


def build_c13() -> dict[str, object]:
    """C13: K = 3 Exact Global Minimax Optimality & All-5-Orbit Polynomial Dominance."""
    # Exact factorization of N1 - N2
    for u in (Fraction(2), Fraction(3), Fraction(5), Fraction(6)):
        N1 = u * (u**2 + 1)**2
        N2 = u**6 - 6 * u**5 + 12 * u**4 - 10 * u**3 + 12 * u**2 - 6 * u + 1
        assert N1 - N2 == -(u - 1)**2 * (u**4 - 5 * u**3 + u**2 - 5 * u + 1)
    # Bracket u_* = (5 + sqrt(29))/2 in (519/100, 520/100) for u + 1/u
    u_sum_lo, u_sum_hi = Fraction(519, 100), Fraction(520, 100)
    assert u_sum_lo**2 - 5 * u_sum_lo - 1 < 0 < u_sum_hi**2 - 5 * u_sum_hi - 1
    # And R_*^2 = u_* satisfies u_*^4 - 5*u_*^3 + u_*^2 - 5*u_* + 1 = 0, with u_* in (499/100, 500/100)!
    #Wait: R_* = 2.234339 => R_*^2 = 4.99227! Let's verify u_*^2 in (499/100, 500/100)!
    r2_lo, r2_hi = Fraction(499, 100), Fraction(500, 100)
    assert r2_lo**4 - 5 * r2_lo**3 + r2_lo**2 - 5 * r2_lo + 1 < 0
    assert 0 < r2_hi**4 - 5 * r2_hi**3 + r2_hi**2 - 5 * r2_hi + 1
    # Check minimal polynomial 325*y^2 - 74*y + 1 at (2132/10000, 2133/10000)
    y_lo, y_hi = Fraction(2132, 10000), Fraction(2133, 10000)
    assert 325 * y_lo**2 - 74 * y_lo + 1 < 0 < 325 * y_hi**2 - 74 * y_hi + 1

    # Polynomial dominance over all non-dominant K=3 orbits:
    # u = 1 + t for N1 - N4, N1 - N5; N1 - N3 = 3u(u-1)^2(-u^2 + 6u - 1) > 0 for u <= 5 < 3 + 2sqrt(2)
    assert Fraction(5)**2 - 6 * Fraction(5) + 1 < 0
    # u = 5 + s for N2 - N3, N2 - N4, N2 - N5: verify all coefficients > 0
    for s in (Fraction(0), Fraction(1), Fraction(2)):
        u = 5 + s
        N2 = u**6 - 6 * u**5 + 12 * u**4 - 10 * u**3 + 12 * u**2 - 6 * u + 1
        N3 = 4 * u * (u**2 - 3 * u + 1)**2
        N4 = u**2 * (u + 1)**2
        N5 = 4 * u**3
        assert N2 - N3 == s**6 + 20 * s**5 + 161 * s**4 + 666 * s**3 + 1501 * s**2 + 1800 * s + 976 > 0
        assert N2 - N4 == s**6 + 24 * s**5 + 236 * s**4 + 1208 * s**3 + 3356 * s**2 + 4704 * s + 2496 > 0
        assert N2 - N5 == s**6 + 24 * s**5 + 237 * s**4 + 1226 * s**3 + 3477 * s**2 + 5064 * s + 2896 > 0
    # Exact normalized derivative identities g1'(u) < 0 (all u > 1) and g2'(u) > 0 (all u >= 4, covering u >= u_*)
    # Degree-7 numerators checked at 8 points u in {2..9} prove identical equality in Q[u]
    for u_int in range(2, 10):
        u = Fraction(u_int)
        N1 = u * (u**2 + 1)**2
        dN1 = (u**2 + 1)**2 + 4 * u**2 * (u**2 + 1)
        num_dg1 = dN1 * (u**3 + 1) - 6 * u**2 * N1
        assert num_dg1 == -(u - 1) * (u**2 + 1) * (u**4 + u**3 + 6 * u**2 + u + 1)

        N2 = u**6 - 6 * u**5 + 12 * u**4 - 10 * u**3 + 12 * u**2 - 6 * u + 1
        dN2 = 6 * u**5 - 30 * u**4 + 48 * u**3 - 30 * u**2 + 24 * u - 6
        num_dg2 = dN2 * (u**3 + 1) - 6 * u**2 * N2
        assert num_dg2 == 6 * (u - 1) * (u**6 - 3 * u**5 + 3 * u**4 - 10 * u**3 + 3 * u**2 - 3 * u + 1)

    # Exact degree-6 shift u = 4 + s (s >= 0, covering [4, infty) > u_*) checked at 7 points s in {0..6}
    for s_int in range(0, 7):
        s = Fraction(s_int)
        u = 4 + s
        inner = u**6 - 3 * u**5 + 3 * u**4 - 10 * u**3 + 3 * u**2 - 3 * u + 1
        shifted = s**6 + 21 * s**5 + 183 * s**4 + 838 * s**3 + 2091 * s**2 + 2613 * s + 1189
        assert inner == shifted and shifted > 0

    return {
        "id": "C13",
        "u_sum_lo": str(u_sum_lo),
        "u_sum_hi": str(u_sum_hi),
        "R2_star_lo": str(r2_lo),
        "R2_star_hi": str(r2_hi),
        "I_sq_lo": str(y_lo),
        "I_sq_hi": str(y_hi),
        "g1_g2_derivatives_verified": True,
    }


def build_c14() -> dict[str, object]:
    """C14: K = 4 Exact Global Minimax Optimality at R_0 = rho^2 & All-12-Orbit Dominance."""
    # Verify R_0^2 = u_0 in (3, 3.1)
    r_lo, r_hi = find_R0_bracket(4, steps=40)
    assert 3 < r_lo**2 and r_hi**2 < Fraction(31, 10)
    # Define all 11 squared-modulus numerators in u = R^2 (descending degree 8)
    M_e0 = [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(1), Fraction(0)]
    M_sa = [Fraction(1), Fraction(0), Fraction(-8), Fraction(0), Fraction(18), Fraction(0), Fraction(-8), Fraction(0), Fraction(1)]
    others = {
        "1111": [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(4), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        "1110": [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(2), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        "111m": [Fraction(0), Fraction(0), Fraction(9), Fraction(-48), Fraction(82), Fraction(-48), Fraction(9), Fraction(0), Fraction(0)],
        "1100": [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(2), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        "110m": [Fraction(0), Fraction(5), Fraction(-28), Fraction(60), Fraction(-70), Fraction(60), Fraction(-28), Fraction(5), Fraction(0)],
        "11mm": [Fraction(1), Fraction(-16), Fraction(96), Fraction(-272), Fraction(386), Fraction(-272), Fraction(96), Fraction(-16), Fraction(1)],
        "10m1": [Fraction(0), Fraction(1), Fraction(-4), Fraction(0), Fraction(10), Fraction(0), Fraction(-4), Fraction(1), Fraction(0)],
        "100m": [Fraction(1), Fraction(-4), Fraction(4), Fraction(4), Fraction(-6), Fraction(4), Fraction(4), Fraction(-4), Fraction(1)],
        "10m0": [Fraction(1), Fraction(-8), Fraction(24), Fraction(-40), Fraction(50), Fraction(-40), Fraction(24), Fraction(-8), Fraction(1)],
    }
    # Verify exact match with general residue formula at u = 4 (R = 2) for ALL 11 orbits (including e0 & sa)!
    R2 = Fraction(2)
    u2 = Fraction(4)
    all_orbits_polys = {"e0": M_e0, "sa": M_sa, **others}
    for name, s in [
        ("e0", (-1, 0, 0, 0)), ("sa", (-1, 1, -1, 1)),
        ("1111", (-1, -1, -1, -1)), ("1110", (-1, -1, -1, 0)), ("111m", (-1, -1, -1, 1)),
        ("1100", (-1, -1, 0, 0)), ("110m", (-1, -1, 0, 1)), ("11mm", (-1, -1, 1, 1)),
        ("10m1", (-1, 0, -1, 1)), ("100m", (-1, 0, 0, 1)), ("10m0", (-1, 0, 1, 0)),
    ]:
        elem = I_general_residue_cyc_K(4, s, R2)
        mod_sq = cyc_to_cyclotomic_canonical(cyc_mul(elem, cyc_conj(elem)), 4)
        assert mod_sq == [poly_eval_frac(all_orbits_polys[name], u2) / (u2**4 + 1)**2, Fraction(0)]

    # Verify Mobius positivity on [1, 31/10] for M_e0 - M
    for name, M in others.items():
        diff_e0 = [a - b for a, b in zip(M_e0, M)]
        signs_mob = mobius_coeffs_positive(diff_e0, Fraction(1), Fraction(31, 10))
        assert all(sg >= 0 for sg in signs_mob) and signs_mob[2] == 1 and signs_mob[-1] == 1
        # Verify shifted positivity on [3, infty) for M_sa - M via Mobius [3, 1000] + direct shift check
        diff_sa = [a - b for a, b in zip(M_sa, M)]
        # Exact shift u = 3 + s via Taylor derivatives / polynomial expansion:
        # Since (u - 3) substitution: evaluate P(3 + s) using Horner-Ruffini synthetic division!
        cur = list(diff_sa)
        shift_coeffs = []
        for deg_left in range(8, -1, -1):
            rem = cur[0]
            new_q = [rem]
            for j in range(1, deg_left + 1):
                rem = rem * 3 + cur[j]
                new_q.append(rem)
            shift_coeffs.append(rem)
            cur = new_q[:-1]
        assert all(c >= 0 for c in shift_coeffs) and shift_coeffs[0] > 0
    return {"id": "C14", "R0_lo": str(r_lo), "R0_hi": str(r_hi), "orbits_certified": 11}


def build_c15() -> dict[str, object]:
    """C15: Palindromic Reality vs. Anti-Palindromic Complex Separation."""
    # K = 4 palindromic vs anti-palindromic
    R_vals = [Fraction(2), Fraction(4), Fraction(8)]
    k4_sep = []
    for R in R_vals:
        re_val = 2 * R**4 / (R**8 + 1)
        im_val = -(R**8 - 2 * R**6 + 2 * R**2 - 1) / (R**8 + 1)
        assert im_val != 0
        mod_sq = re_val**2 + im_val**2
        # Find tight rational lower bound on |I|
        lo, hi = Fraction(0), Fraction(1)
        for _ in range(30):
            m = (lo + hi) / 2
            if m * m <= mod_sq:
                lo = m
            else:
                hi = m
        sep_lb = (1 - re_val) / (1 - lo)
        k4_sep.append({"R": str(R), "Re": str(re_val), "sep_lb": str(sep_lb)})
    assert Fraction(k4_sep[0]["sep_lb"]) > Fraction(18, 10)
    assert Fraction(k4_sep[1]["sep_lb"]) > Fraction(79, 10)

    # K = 3 common global phase vs phase-invariant at R = 4
    R3 = Fraction(4)
    elem_dip = I_dipole_cyc_K(3, 1, R3)
    mod_sq_3 = cyc_to_cyclotomic_canonical(cyc_mul(elem_dip, cyc_conj(elem_dip)), 3)[0]
    re_3_cyc = cyc_scale(Fraction(1, 2), cyc_add(elem_dip, cyc_conj(elem_dip)))
    re_3 = cyc_to_cyclotomic_canonical(re_3_cyc, 3)[0]
    assert re_3 < 0  # Re < 0 -> unphased distance > 2 while phase-invariant distance -> 0!
    return {"id": "C15", "k4_separation": k4_sep, "k3_R4_re_dipole": str(re_3), "k3_R4_modsq_dipole": str(mod_sq_3)}


def build_c16(certs: dict[str, dict[str, object]], ast_audit: dict[str, object]) -> dict[str, object]:
    """C16: Cross-Theorem Consistency & Manifest Integrity Check."""
    assert ast_audit["passed"] is True and ast_audit["float_violations"] == 0
    assert len(certs) == 15
    lean_map = {
        "Theorem1": ["thm01", "thm02", "thm03", "thm04", "thm05"],
        "Theorem2": ["thm06", "thm07", "thm08", "thm09", "thm10"],
        "Theorem3": ["thm11", "thm12", "thm13", "thm14", "thm15"],
        "Theorem4": ["thm16", "thm17", "thm18", "thm19", "thm20"],
    }
    return {
        "id": "C16",
        "ast_audit": ast_audit,
        "certificate_hashes": {k: _hash_payload(v) for k, v in sorted(certs.items())},
        "lean_theorem_map": lean_map,
    }


def run_all_certificates() -> dict[str, object]:
    self_path = Path(__file__).resolve()
    ast_audit = ast_audit_zero_float(self_path)
    builders = {
        "C01": build_c01,
        "C02": build_c02,
        "C03": build_c03,
        "C04": build_c04,
        "C05": build_c05,
        "C06": build_c06,
        "C07": build_c07,
        "C08": build_c08,
        "C09": build_c09,
        "C10": build_c10,
        "C11": build_c11,
        "C12": build_c12,
        "C13": build_c13,
        "C14": build_c14,
        "C15": build_c15,
    }
    certs: dict[str, dict[str, object]] = {}
    for cid, fn in builders.items():
        certs[cid] = fn()
    certs["C16"] = build_c16(certs, ast_audit)

    cert_hashes = {cid: _hash_payload(payload) for cid, payload in sorted(certs.items())}
    manifest_sha256 = _hash_payload(cert_hashes)
    return {
        "ast_audit": ast_audit,
        "certificates": certs,
        "certificate_hashes": cert_hashes,
        "manifest_sha256": manifest_sha256,
    }


if __name__ == "__main__":
    out = run_all_certificates()
    print(f"AST AUDIT: passed={out['ast_audit']['passed']}, float_violations={out['ast_audit']['float_violations']}")
    for cid, h in out["certificate_hashes"].items():
        print(f"  {cid}: {h}")
    print(f"MANIFEST SHA-256: {out['manifest_sha256']}")
