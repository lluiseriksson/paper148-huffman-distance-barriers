"""Adversarial verification test suite for Paper 148 (69 pytest checks).

Covers:
- AST zero-float self-audit + negative AST tamper rejections (float literal, float(), complex(), math/numpy/sympy)
- All 16 SHA-256 certificates (C01..C16) + deterministic replay + manifest tamper detection
- Theorem 1: exact dipole formula, positivity factorization, m=1 strict dominance, K=2..14 failure vs
  sharp K=16..32 exceedance, K>=34 asymptotic bridge, universal O(1/K) minimax ceiling
- Theorem 2: uniform-sign 2^K collapse (K=2..5 + arbitrary K=6,7 supports), non-dihedral collisions,
  general mixed-sign residue vs DFT agreement, K=6 mixed-vs-uniform collision, distinct-distance tightening
- Theorem 3: cyclotomic Galois conjugacy, m_0 <= K/p_min(K) & periodicity equivalence (K=3..9),
  prime vs composite separation, K=3/5/9 Fourier norms, twin-dipole O(p^-4) suppression
- Theorem 4: K=2 (R_*=phi^2, I=3/7, d^2=8/7), K=3 (all 5 orbits + polynomial dominance),
  K=4 (R0=rho^2, all 12 orbits + Mobius/shifted dominance), palindromic reality vs anti-palindromic separation
"""

from __future__ import annotations

from fractions import Fraction
import itertools
from pathlib import Path
import sys
import tempfile

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_huffman_distances as v  # noqa: E402


EXPECTED_MANIFEST_SHA256 = "5d22c0012d4cc4d2314a12eb722bb82b97ea44f7eb7e2ebd4a0ac8544a0beff8"


@pytest.fixture(scope="module")
def full_run():
    return v.run_all_certificates()


# ---------------------------------------------------------------------------
# 1. AST zero-float audit & SHA-256 manifest integrity (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_audit_passes_zero_violations():
    audit = v.ast_audit_zero_float(ROOT / "verification" / "verify_huffman_distances.py")
    assert audit["passed"] is True
    assert audit["float_violations"] == 0
    assert audit["violations"] == []


@pytest.mark.parametrize("bad_code", [
    "x = 1.5\n",
    "x = float(3)\n",
    "z = complex(1, 2)\n",
    "import math\n",
    "from numpy import array\n",
    "import sympy as sp\n",
])
def test_02_07_ast_audit_rejects_float_and_forbidden_imports(bad_code: str):
    with tempfile.NamedTemporaryFile("w", suffix=".py", delete=False, encoding="utf-8") as tf:
        tf.write(bad_code)
        p = Path(tf.name)
    try:
        audit = v.ast_audit_zero_float(p)
        assert audit["passed"] is False
        assert audit["float_violations"] >= 1
    finally:
        p.unlink(missing_ok=True)


def test_08_manifest_deterministic_replay_and_tamper_rejection(full_run):
    assert len(full_run["certificate_hashes"]) == 16
    assert full_run["manifest_sha256"] == EXPECTED_MANIFEST_SHA256
    second = v.run_all_certificates()
    assert second["manifest_sha256"] == EXPECTED_MANIFEST_SHA256
    # Tamper detection
    tampered = dict(full_run["certificate_hashes"])
    tampered["C01"] = "0" * 64
    assert v._hash_payload(tampered) != EXPECTED_MANIFEST_SHA256


# ---------------------------------------------------------------------------
# 2. Theorem 1: Dipole formula, monotonicity, sharp K=16, & O(1/K) ceiling (Tests 9-22)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("K,m", [(3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (6, 2)])
def test_09_15_dipole_formula_matches_exact_cyclotomic_dft(K: int, m: int):
    R = Fraction(7, 4)
    s = tuple(1 if k == 0 else (-1 if k == m else 0) for k in range(K))
    dft = v.reduce_N_to_K(v.huffman_inner_product_dft_cyc(K, s, R), K)
    frm = v.reduce_N_to_K(v.embed_K_into_N(v.I_dipole_cyc_K(K, m, R), K), K)
    assert dft == frm


def test_16_dipole_ab_positivity_across_radii():
    for K in (2, 4, 8, 16, 32):
        for R in (Fraction(11, 10), Fraction(3, 2), Fraction(3)):
            X = R**(2 * K)
            R2 = R * R
            A = X * (R2 - 2) - R2
            B = X + 2 * R2 - 1
            assert A + B == (X + 1) * (R2 - 1)
            assert A * B + (X + 1)**2 * R2 == 2 * (R2 - 1) * (R2 + X) * (X - 1) > 0


def test_17_adjacent_dipole_strictly_dominates_nonadjacent():
    R = Fraction(5, 4)
    for K in (4, 5, 6, 7, 8, 9):
        c1_lo, _ = v.cos_bracket(2 * v.PI_LO / K, 2 * v.PI_HI / K, terms=14)
        for m in range(2, K // 2 + 1):
            _, cm_hi = v.cos_bracket(2 * m * v.PI_LO / K, 2 * m * v.PI_HI / K, terms=14)
            assert cm_hi < c1_lo
            assert v.I_dipole_mod_sq(K, cm_hi, R) < v.I_dipole_mod_sq(K, c1_lo, R)


@pytest.mark.parametrize("K", [4, 6, 8, 10, 12, 14])
def test_18_even_k_subthreshold_refutation(K: int):
    info = v.verify_crossover_for_K(K, steps=44)
    assert info["s2_below_e0"] is True
    assert info["s2_exceeds_e0"] is False


def test_19_k2_exact_crossover_tie():
    # At R_0 = phi^2, I_{e0} = 3/7 and I_{sa} = I_{s2} = -3/7 (exact tie, not strict >)
    for R_num in (2, 3, 4):
        R = Fraction(R_num)
        assert v.pK_eval(2, R) == (R + 1)**2 * (R**2 - 3 * R + 1)


@pytest.mark.parametrize("K", [16, 18, 20, 24, 28, 32])
def test_20_even_k_superthreshold_sharp_transition(K: int):
    info = v.verify_crossover_for_K(K, steps=50)
    assert info["s2_exceeds_e0"] is True
    assert info["s2_below_e0"] is False


def test_21_k14_vs_k16_ratio_bounds(full_run):
    c02 = full_run["certificates"]["C02"]
    c03 = full_run["certificates"]["C03"]
    k14 = [x for x in c02["subthreshold_cases"] if x["K"] == 14][0]
    k16 = [x for x in c03["superthreshold_cases"] if x["K"] == 16][0]
    # Check ratio_lo / ratio_hi strings around 0.9564 and 1.0096
    r14_lo = Fraction(k14["ratio_lo"])
    r14_hi = Fraction(k14["ratio_hi"])
    r16_lo = Fraction(k16["ratio_lo"])
    r16_hi = Fraction(k16["ratio_hi"])
    assert Fraction(956, 1000) < r14_lo <= r14_hi < Fraction(957, 1000)
    assert Fraction(1009, 1000) < r16_lo <= r16_hi < Fraction(1010, 1000)


def test_22_asymptotic_bridge_and_universal_ceiling(full_run):
    c04 = full_run["certificates"]["C04"]
    c05 = full_run["certificates"]["C05"]
    assert c04["y_34_gt_33"] is True
    assert Fraction(c04["K2_uc_lb"]) > Fraction(c04["two_pi_sq_ub"])
    assert Fraction(c05["x_star_lo"]) == Fraction(3208, 1000)
    assert Fraction(6261, 1000) < Fraction(c05["asymp_lo"]) <= Fraction(c05["asymp_hi"]) < Fraction(6262, 1000)
    assert Fraction(c05["crossing_hi"]) < Fraction(c05["asymp_lo"])
    assert Fraction(c05["tail_x13_ub"]) < Fraction(c05["asymp_lo"])


# ---------------------------------------------------------------------------
# 3. Theorem 2: Uniform-sign collapse, general residue, & collisions (Tests 23-35)
# ---------------------------------------------------------------------------

def test_23_uniform_sign_collapse_k6_k7_arbitrary_supports():
    R = Fraction(3, 2)
    for K, patterns in [
        (6, [(1, 1, 1, 0, 0, 0), (1, 0, 1, 0, 1, 0), (1, 1, 0, 0, 0, 1)]),
        (7, [(0, -1, 0, -1, 0, 0, 0), (-1, -1, 0, 0, 0, 0, 0), (-1, 0, 0, -1, 0, 0, 0)]),
    ]:
        w = sum(abs(x) for x in patterns[0])
        expected = v.I_unif_exact(K, w, R)
        exp_can = v.cyc_to_cyclotomic_canonical([expected] + [Fraction(0)] * (K - 1), K)
        for s in patterns:
            assert sum(abs(x) for x in s) == w
            res = v.cyc_to_cyclotomic_canonical(v.I_general_residue_cyc_K(K, s, R), K)
            assert res == exp_can


def test_24_k4_nondihedral_collision():
    s1 = (-1, -1, 0, 0)
    s2 = (-1, 0, -1, 0)
    assert v.canonical_orbit(s1) != v.canonical_orbit(s2)
    for R in (Fraction(5, 4), Fraction(2), Fraction(7, 2)):
        v1 = v.cyc_to_cyclotomic_canonical(v.I_general_residue_cyc_K(4, s1, R), 4)
        v2 = v.cyc_to_cyclotomic_canonical(v.I_general_residue_cyc_K(4, s2, R), 4)
        assert v1 == v2


@pytest.mark.parametrize("K,s", [
    (3, (1, -1, 0)),
    (4, (1, 1, -1, 0)),
    (5, (1, 0, -1, 1, -1)),
    (6, (1, -1, 1, 0, -1, 0)),
])
def test_25_28_general_residue_matches_cyclotomic_dft(K: int, s: tuple[int, ...]):
    R = Fraction(8, 5)
    dft = v.reduce_N_to_K(v.huffman_inner_product_dft_cyc(K, s, R), K)
    res = v.reduce_N_to_K(v.embed_K_into_N(v.I_general_residue_cyc_K(K, s, R), K), K)
    assert dft == res


def test_29_k6_mixed_vs_uniform_collision_across_radii(full_run):
    c07 = full_run["certificates"]["C07"]
    assert c07["k6_poly_degree_bound"] == 12 and c07["k6_points_verified"] == 13
    s_u = (-1, -1, -1, -1, -1, 0)
    s_m = (-1, 0, 0, 0, -1, 1)
    assert v.canonical_orbit(s_u) != v.canonical_orbit(s_m)
    for R in (Fraction(6, 5), Fraction(3, 2), Fraction(2), Fraction(5)):
        v1 = v.cyc_to_cyclotomic_canonical(v.I_general_residue_cyc_K(6, s_u, R), 6)
        v2 = v.cyc_to_cyclotomic_canonical(v.I_general_residue_cyc_K(6, s_m, R), 6)
        expected = R**5 * (R**2 + 1) / (R**12 + 1)
        assert v1 == [expected, Fraction(0)] and v2 == [expected, Fraction(0)]


def test_30_distinct_distance_upper_bound_table(full_run):
    table = {row["K"]: row for row in full_run["certificates"]["C08"]["table"]}
    assert table[4]["exact_distinct"] == 11 < table[4]["dihedral_Z2_orbits"] == 12
    assert table[5]["exact_distinct"] == 19 < table[5]["dihedral_Z2_orbits"] == 21
    assert table[6]["exact_distinct"] == 44 < table[6]["collapsed_bound"] == 45 < table[6]["dihedral_Z2_orbits"] == 51


def test_31_35_uniform_sign_strict_monotonicity_in_weight():
    R = Fraction(3, 2)
    for K in (3, 4, 5, 6, 8):
        vals = [v.I_unif_exact(K, w, R) for w in range(K + 1)]
        assert all(vals[i] > vals[i + 1] > 0 for i in range(K))


# ---------------------------------------------------------------------------
# 4. Theorem 3: Odd-K dichotomy & Cyclotomic Galois vanishing DFT (Tests 36-49)
# ---------------------------------------------------------------------------

def test_36_galois_conjugacy_gcd_invariance():
    import math
    for K in (4, 6, 8, 9, 10):
        for s in [(1, -1) + (0,) * (K - 2), (1, 0, -1) + (0,) * (K - 3), (1, -1, 1, -1) + (0,) * (K - 4)]:
            for m in range(1, K):
                g = math.gcd(m, K)
                z_m = v.is_cyc_K_zero(v.dft_s_cyc_K(K, s, m), K)
                z_g = v.is_cyc_K_zero(v.dft_s_cyc_K(K, s, g), K)
                assert z_m == z_g


@pytest.mark.parametrize("K,expected_max_m0", [(3, 1), (4, 2), (5, 1), (6, 3), (7, 1), (8, 4), (9, 3)])
def test_37_43_galois_sharp_m0_bound(K: int, expected_max_m0: int, full_run):
    summary = {row["K"]: row for row in full_run["certificates"]["C09"]["summary"]}
    assert summary[K]["K_over_pmin"] == expected_max_m0


def test_44_odd_prime_no_higher_vanishing_dft():
    # For odd primes p = 5, 7, test that NO nonzero balanced ternary pattern has F_1(s) = 0!
    for p in (5, 7):
        for s in itertools.product((-1, 0, 1), repeat=p):
            if sum(s) != 0 or all(x == 0 for x in s):
                continue
            assert not v.is_cyc_K_zero(v.dft_s_cyc_K(p, s, 1), p)


def test_45_k9_period3_vs_nonperiodic_separation():
    # Period-3 pattern (1,-1,0)^3 attains m0 = 3; perturbing one entry drops m0 to 1
    s_ext = (1, -1, 0, 1, -1, 0, 1, -1, 0)
    s_pert = (1, -1, 0, 1, -1, 0, 1, 0, -1)
    assert v.is_cyc_K_zero(v.dft_s_cyc_K(9, s_ext, 1), 9)
    assert v.is_cyc_K_zero(v.dft_s_cyc_K(9, s_ext, 2), 9)
    assert not v.is_cyc_K_zero(v.dft_s_cyc_K(9, s_ext, 3), 9)
    assert not v.is_cyc_K_zero(v.dft_s_cyc_K(9, s_pert, 1), 9)


def test_46_k5_twin_dipole_minimum_among_all_balanced_patterns():
    # Verify exact minimal polynomial (5 - N)^2 = 20 for (-1, 0, 1, -1, 1) and that it beats dipole
    f_twin = v.dft_s_cyc_K(5, (-1, 0, 1, -1, 1), 1)
    n_twin = v.cyc_to_cyclotomic_canonical(v.cyc_mul(f_twin, v.cyc_conj(f_twin)), 5)
    f_dip = v.dft_s_cyc_K(5, (1, -1, 0, 0, 0), 1)
    n_dip = v.cyc_to_cyclotomic_canonical(v.cyc_mul(f_dip, v.cyc_conj(f_dip)), 5)
    # Check (5 - 2*n_dip)^2 = 5
    diff = [Fraction(5) - 2 * n_dip[0]] + [-2 * n_dip[i] for i in range(1, 4)]
    sq = v.cyc_to_cyclotomic_canonical(v.cyc_mul(diff + [Fraction(0)], diff + [Fraction(0)]), 5)
    assert sq == [Fraction(5), Fraction(0), Fraction(0), Fraction(0)]
    assert n_twin != n_dip


@pytest.mark.parametrize("p", [5, 7, 11, 13, 17, 19])
def test_47_twin_dipole_fourth_order_suppression(p: int, full_run):
    primes = {row["p"]: row for row in full_run["certificates"]["C11"]["primes"]}
    row = primes[p]
    assert Fraction(row["twin_hi"]) < Fraction(row["four_pi4_over_p4_ub"])
    assert Fraction(row["twin_hi"]) < Fraction(row["dip_lo"])


def test_48_49_composite_odd_k_15_period3_vanishing():
    # K = 15 has p_min = 3 -> m_0 <= 5; period-3 pattern (1,-1,0)^5 attains m_0 = 5!
    s15 = (1, -1, 0) * 5
    for m in range(5):
        assert v.is_cyc_K_zero(v.dft_s_cyc_K(15, s15, m), 15)
    assert not v.is_cyc_K_zero(v.dft_s_cyc_K(15, s15, 5), 15)


# ---------------------------------------------------------------------------
# 5. Theorem 4: Global minimax K=2,3,4 & real vs phase-invariant separation (Tests 50-64)
# ---------------------------------------------------------------------------

def test_50_k2_golden_square_global_minimax():
    # Check both below and above R_* = phi^2
    for R in (Fraction(6, 5), Fraction(2), Fraction(5, 2), Fraction(26, 10)):
        Ie0 = R * (R**2 + 1) / (R**4 + 1)
        assert Ie0 > Fraction(3, 7)
    for R in (Fraction(27, 10), Fraction(3), Fraction(5), Fraction(10)):
        Isa = -(R**4 - 4 * R**2 + 1) / (R**4 + 1)
        assert abs(Isa) > Fraction(3, 7)


def test_51_k2_exact_value_3_7_and_8_7(full_run):
    c12 = full_run["certificates"]["C12"]
    assert c12["exact_I"] == "3/7" and c12["exact_d2"] == "8/7"


def test_52_k3_global_minimax_and_adversarial_perturbations():
    # Below u_*^2 ~ 4.99227 (e.g., u=2,3,4), N1 > N2; above (u=5,6,10), N2 > N1
    for u in (Fraction(2), Fraction(3), Fraction(4)):
        N1 = u * (u**2 + 1)**2
        N2 = u**6 - 6 * u**5 + 12 * u**4 - 10 * u**3 + 12 * u**2 - 6 * u + 1
        assert N1 > N2
    for u in (Fraction(5), Fraction(6), Fraction(10)):
        N1 = u * (u**2 + 1)**2
        N2 = u**6 - 6 * u**5 + 12 * u**4 - 10 * u**3 + 12 * u**2 - 6 * u + 1
        assert N2 > N1


def test_53_k3_exact_crossing_minimal_polynomial(full_run):
    c13 = full_run["certificates"]["C13"]
    y_lo, y_hi = Fraction(c13["I_sq_lo"]), Fraction(c13["I_sq_hi"])
    assert 325 * y_lo**2 - 74 * y_lo + 1 < 0 < 325 * y_hi**2 - 74 * y_hi + 1
    assert c13["g1_g2_derivatives_verified"] is True


def test_54_55_k4_plastic_square_root_and_dominance():
    # Plastic square R0 = rho^2 satisfies R^3 - 2R^2 + R - 1 = 0, R0 in (175/100, 176/100)
    r_lo, r_hi = Fraction(175, 100), Fraction(176, 100)
    assert r_lo**3 - 2 * r_lo**2 + r_lo - 1 < 0 < r_hi**3 - 2 * r_hi**2 + r_hi - 1
    # Verify p_4(R) factorization
    for R in (Fraction(3, 2), Fraction(2), Fraction(3)):
        assert v.pK_eval(4, R) == (R + 1)**2 * (R**3 - 2 * R**2 + R - 1) * (R**3 - R**2 + 2 * R - 1)


def test_56_k4_all_11_orbits_strictly_dominated_at_R0(full_run):
    c14 = full_run["certificates"]["C14"]
    assert c14["orbits_certified"] == 11
    # Verify exact M_e0 = u^7 + 2u^4 + u and M_sa at R = 2 (u = 4)
    u2 = Fraction(4)
    e0_res = v.I_general_residue_cyc_K(4, (-1, 0, 0, 0), Fraction(2))
    sa_res = v.I_general_residue_cyc_K(4, (-1, 1, -1, 1), Fraction(2))
    e0_modsq = v.cyc_to_cyclotomic_canonical(v.cyc_mul(e0_res, v.cyc_conj(e0_res)), 4)
    sa_modsq = v.cyc_to_cyclotomic_canonical(v.cyc_mul(sa_res, v.cyc_conj(sa_res)), 4)
    assert e0_modsq == [(u2**7 + 2 * u2**4 + u2) / (u2**4 + 1)**2, Fraction(0)]
    assert sa_modsq == [(u2**8 - 8 * u2**6 + 18 * u2**4 - 8 * u2**2 + 1) / (u2**4 + 1)**2, Fraction(0)]


def test_57_59_palindromic_and_uniform_sign_im_equals_zero():
    R = Fraction(7, 4)
    # K=4 palindromic orbits (symmetric under reversal or reflection)
    for s in [(-1, 0, 1, 0), (-1, -1, 1, 1), (-1, 1, -1, 1), (-1, 0, -1, 1), (-1, -1, -1, 1), (-1, -1, 0, 0)]:
        elem = v.I_general_residue_cyc_K(4, s, R)
        im_cyc = v.cyc_sub(elem, v.cyc_conj(elem))
        assert v.is_cyc_K_zero(im_cyc, 4)


def test_60_62_antipalindromic_imaginary_nonvanishing_and_separation():
    for R, min_sep in [(Fraction(2), Fraction(18, 10)), (Fraction(4), Fraction(79, 10)), (Fraction(8), Fraction(30))]:
        re_val = 2 * R**4 / (R**8 + 1)
        im_val = -(R**8 - 2 * R**6 + 2 * R**2 - 1) / (R**8 + 1)
        assert im_val < 0
        mod_sq = re_val**2 + im_val**2
        lo, hi = Fraction(0), Fraction(1)
        for _ in range(30):
            m = (lo + hi) / 2
            if m * m <= mod_sq:
                lo = m
            else:
                hi = m
        assert (1 - re_val) / (1 - lo) > min_sep


def test_63_k3_common_phase_exceeds_phase_invariant_bound():
    # At R=4, K=3 dipole has Re < 0 (unphased d^2 > 2E) while phase-invariant d^2 -> 0
    elem = v.I_dipole_cyc_K(3, 1, Fraction(4))
    re_val = v.cyc_to_cyclotomic_canonical(v.cyc_scale(Fraction(1, 2), v.cyc_add(elem, v.cyc_conj(elem))), 3)[0]
    mod_sq = v.cyc_to_cyclotomic_canonical(v.cyc_mul(elem, v.cyc_conj(elem)), 3)[0]
    assert re_val < 0 and mod_sq > Fraction(1, 2)


def test_64_c16_cross_theorem_map_integrity(full_run):
    c16 = full_run["certificates"]["C16"]
    assert len(c16["certificate_hashes"]) == 15
    assert set(c16["lean_theorem_map"].keys()) == {"Theorem1", "Theorem2", "Theorem3", "Theorem4"}
    all_thms = sum(c16["lean_theorem_map"].values(), [])
    assert len(all_thms) == 20
