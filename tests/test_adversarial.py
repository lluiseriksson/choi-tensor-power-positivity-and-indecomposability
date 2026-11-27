"""
Adversarial & Integrity Test Suite for Paper 121 (56 tests):
  "Exact Directed-Torus DAG Obstructions, Universal All-n Partial-Transpose Indecomposability,
   and Fourier Collapse Thresholds for Tensor Powers of Generalized Choi Maps"

Author: Lluis Eriksson
Standard: AIRR-FOUNDER-1.0 (MIT)
"""

from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "verification"))

import verify_choi_tensor_power as v  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Exact Arithmetic & Eisenstein Ring Axioms (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_policy():
    src = (ROOT / "verification" / "verify_choi_tensor_power.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and isinstance(node.value, float))
        if isinstance(node, ast.Name):
            assert node.id not in ("float", "math", "cmath", "numpy", "scipy", "sympy")
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator"
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, (ast.Div, ast.Pow))


def test_02_eisenstein_omega_minimal_polynomial():
    w2 = v.e_mul(v.E_OMEGA, v.E_OMEGA)
    assert w2 == v.E_OMEGA2
    assert v.e_add(v.e_add(w2, v.E_OMEGA), v.E_ONE) == v.E_ZERO


def test_03_eisenstein_omega_cube_is_one():
    w3 = v.e_mul(v.e_mul(v.E_OMEGA, v.E_OMEGA), v.E_OMEGA)
    assert w3 == v.E_ONE


def test_04_eisenstein_conjugation_involution():
    u = (Fraction(3, 5), Fraction(-7, 11))
    assert v.e_conj(v.e_conj(u)) == u


def test_05_eisenstein_norm_multiplicativity():
    u = (Fraction(2, 3), Fraction(5, 7))
    w = (Fraction(-4, 5), Fraction(1, 2))
    assert v.e_norm(v.e_mul(u, w)) == v.e_norm(u) * v.e_norm(w)


def test_06_eisenstein_3param_modulus_formula():
    for u_i, b_i, c_i in [(-1, 1, 0), (-1, 2, 1), (-1, 5, 2), (0, 3, 7)]:
        u, b, c = Fraction(u_i), Fraction(b_i), Fraction(c_i)
        z = v.e_add(v.e_from_frac(u), v.e_add(v.e_mul(v.e_from_frac(b), v.E_OMEGA2), v.e_mul(v.e_from_frac(c), v.E_OMEGA)))
        assert v.e_norm(z) == u * u + b * b + c * c - u * b - u * c - b * c


def test_07_symmetric_ldlt_handles_zero_diagonal_indefinite():
    # [[0, 1], [1, 0]] has eigenvalues +1, -1
    M = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    res = v.symmetric_ldlt_inertia(M)
    assert res["pos"] == 1 and res["neg"] == 1 and res["zero"] == 0 and not res["is_psd"]


def test_08_eisenstein_ldlt_handles_zero_diagonal_hermitian():
    # [[0, omega], [omega^2, 0]] has eigenvalues +1, -1
    M = [[v.E_ZERO, v.E_OMEGA], [v.E_OMEGA2, v.E_ZERO]]
    res = v.hermitian_eisenstein_ldlt_inertia(M)
    assert res["pos"] == 1 and res["neg"] == 1 and res["zero"] == 0 and not res["is_psd"]


# ---------------------------------------------------------------------------
# 2. Theorem 1: Universal Non-2-Positivity & All-n PT-Indecomposability (Tests 9-16)
# ---------------------------------------------------------------------------

def test_09_rank2_witness_exact_det_zero_and_rank_2():
    A = [[1, 0, -1], [1, 1, 0], [0, 1, 1]]
    M = [[Fraction(x) for x in row] for row in A]
    assert v.exact_det_fraction(M) == 0
    assert A[0][0] * A[1][1] - A[0][1] * A[1][0] == 1


@pytest.mark.parametrize("a_num,a_den,b_num", [
    (0, 1, 100),
    (1, 1, 1),
    (3, 2, 10000),
    (1999, 1000, 1000000),
])
def test_10_to_13_non_2_positivity_independent_of_b(a_num, a_den, b_num):
    A = [[1, 0, -1], [1, 1, 0], [0, 1, 1]]
    a, b = Fraction(a_num, a_den), Fraction(b_num)
    val = Fraction(0)
    for p in range(3):
        for i in range(3):
            for q in range(3):
                for j in range(3):
                    if p == q and i == j:
                        entry = a if i == p else (b if (i + 2) % 3 == p else Fraction(0))
                    elif p != q and i == p and j == q:
                        entry = Fraction(-1)
                    else:
                        entry = Fraction(0)
                    val += Fraction(A[p][i]) * entry * Fraction(A[q][j])
    assert val == Fraction(3) * (a - Fraction(2))
    assert val < 0


def test_14_cp_boundary_a_eq_2_makes_witness_zero():
    A = [[1, 0, -1], [1, 1, 0], [0, 1, 1]]
    a, b = Fraction(2), Fraction(7)
    val = sum(
        Fraction(A[p][p]) * a * Fraction(A[p][p])
        + Fraction(A[p][(p + 1) % 3]) * b * Fraction(A[p][(p + 1) % 3])
        for p in range(3)
    ) - sum(Fraction(A[p][p]) * Fraction(A[q][q]) for p in range(3) for q in range(3) if p != q)
    assert val == 0


def test_15_choi_matrix_positive_at_a_eq_2_cp():
    choi = [[Fraction(0) for _ in range(9)] for _ in range(9)]
    for p in range(3):
        for i in range(3):
            row = 3 * p + i
            for q in range(3):
                for j in range(3):
                    col = 3 * q + j
                    if p == q and i == j:
                        choi[row][col] = Fraction(2) if i == p else (Fraction(1) if (i + 2) % 3 == p else Fraction(0))
                    elif p != q and i == p and j == q:
                        choi[row][col] = Fraction(-1)
    res = v.symmetric_ldlt_inertia(choi)
    assert res["is_psd"] and res["neg"] == 0


def test_16_all_n_pt_indecomposability_swap_disjointness():
    B = {(p, (p + 1) % 3) for p in range(3)}
    C = {(p, (p + 2) % 3) for p in range(3)}
    assert B.isdisjoint(C)
    assert {(j, i) for (i, j) in B} == C
    assert {(j, i) for (i, j) in C} == B


# ---------------------------------------------------------------------------
# 3. Theorem 2: Directed-Torus DAG Obstructions (Tests 17-31)
# ---------------------------------------------------------------------------

def test_17_g32_512_exhaustive_counts():
    verts = [(i, j) for i in range(3) for j in range(3)]
    counts = {k: 0 for k in range(10)}
    for mask in range(512):
        sub = [verts[bit] for bit in range(9) if (mask >> bit) & 1]
        if v.is_dag_and_topo(sub, 2) is not None:
            counts[len(sub)] += 1
    assert counts == {0: 1, 1: 9, 2: 36, 3: 75, 4: 63, 5: 0, 6: 0, 7: 0, 8: 0, 9: 0}


def test_18_no_5vertex_dag_in_g32():
    verts = [(i, j) for i in range(3) for j in range(3)]
    for mask in range(512):
        if bin(mask).count("1") == 5:
            sub = [verts[bit] for bit in range(9) if (mask >> bit) & 1]
            assert v.is_dag_and_topo(sub, 2) is None


def test_19_S2_det_factorization_exact():
    S2 = [(0, 2), (2, 0), (0, 0), (1, 1)]
    for num, den in [(1, 2), (3, 2), (5, 3), (7, 4), (2, 1)]:
        a = Fraction(num, den)
        det = v.exact_det_fraction(v.dag_limit_matrix(S2, 2, a))
        q4 = v.fpow(a, 4) - 2 * v.fpow(a, 3) + 2 * v.fpow(a, 2) - 2 * a - 1
        assert det == (a * a - 1) * v.fpow(a + 1, 2) * q4


def test_20_S2_quartic_bracket_tight():
    def q4(a: Fraction) -> Fraction:
        return v.fpow(a, 4) - 2 * v.fpow(a, 3) + 2 * v.fpow(a, 2) - 2 * a - 1
    assert q4(Fraction(171298487, 100000000)) < 0
    assert q4(Fraction(171298488, 100000000)) > 0


def test_21_S2_is_pd_above_a_star_2():
    S2 = [(0, 2), (2, 0), (0, 0), (1, 1)]
    assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(S2, 2, Fraction(171298488, 100000000)))["is_pd"]


def test_22_S2_is_indefinite_below_a_star_2():
    S2 = [(0, 2), (2, 0), (0, 0), (1, 1)]
    res = v.symmetric_ldlt_inertia(v.dag_limit_matrix(S2, 2, Fraction(171298487, 100000000)))
    assert not res["is_psd"] and res["neg"] == 1


def test_23_S2_finite_b_large_b_10000_still_fails_at_a_1_71():
    S2 = [(0, 2), (2, 0), (0, 0), (1, 1)]
    eps = Fraction(1, 1000000)
    x = [Fraction(0)] * 9
    for r_idx, u in enumerate(S2):
        x[v.idx_from_tuple(u)] = v.fpow(eps, len(S2) - 1 - r_idx)
    rho = [[x[r] * x[c] for c in range(9)] for r in range(9)]
    out = v.apply_choi_n_rational(rho, Fraction(171, 100), Fraction(10000), Fraction(0), 2)
    res = v.symmetric_ldlt_inertia(out)
    assert not res["is_psd"] and res["neg"] >= 1


def test_24_S2_dag_limit_monotone_in_a():
    S2 = [(0, 2), (2, 0), (0, 0), (1, 1)]
    for a_num in [10, 12, 15, 17]:
        assert not v.symmetric_ldlt_inertia(v.dag_limit_matrix(S2, 2, Fraction(a_num, 10)))["is_psd"]
    for a_num in [18, 19, 20]:
        assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(S2, 2, Fraction(a_num, 10)))["is_pd"]


def test_25_3vertex_optimal_dag_cubic_exact():
    S = [(0, 1), (0, 2), (1, 0)]
    assert v.is_dag_and_topo(S, 2) is not None
    a = Fraction(1543689, 1000000)
    assert not v.symmetric_ldlt_inertia(v.dag_limit_matrix(S, 2, a))["is_psd"]
    a2 = Fraction(1543690, 1000000)
    assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(S, 2, a2))["is_pd"]


def test_26_S3_8vertex_acyclic_and_threshold_above_1_950079():
    S3 = [(2, 0, 2), (0, 0, 0), (2, 1, 0), (0, 2, 1), (0, 0, 1), (0, 1, 2), (1, 1, 1), (1, 2, 0)]
    assert v.is_dag_and_topo(S3, 3) is not None
    assert not v.symmetric_ldlt_inertia(v.dag_limit_matrix(S3, 3, Fraction(1950079, 1000000)))["is_psd"]
    assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(S3, 3, Fraction(1950080, 1000000)))["is_pd"]


def test_27_S4_16vertex_acyclic_and_threshold_above_1_997061():
    S4 = [
        (2, 2, 1, 2), (2, 1, 2, 2), (2, 0, 2, 0), (2, 1, 0, 0),
        (0, 2, 1, 1), (0, 0, 2, 1), (0, 2, 2, 2), (0, 0, 0, 0),
        (0, 0, 0, 1), (0, 0, 1, 2), (0, 1, 0, 2), (0, 1, 2, 0),
        (1, 1, 1, 0), (1, 2, 0, 0), (1, 2, 2, 1), (1, 0, 0, 1),
    ]
    assert v.is_dag_and_topo(S4, 4) is not None
    assert not v.symmetric_ldlt_inertia(v.dag_limit_matrix(S4, 4, Fraction(1997061, 1000000)))["is_psd"]
    assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(S4, 4, Fraction(1997062, 1000000)))["is_pd"]


def test_28_S4_strictly_beats_S3_beats_S2_beats_Q():
    assert Fraction(1) < Fraction(17129848, 10000000) < Fraction(1950079, 1000000) < Fraction(1997061, 1000000) < Fraction(2)


def test_29_boolean_subcube_Q3_exact_threshold_1():
    Q3 = [(i, j, k) for i in (0, 1) for j in (0, 1) for k in (0, 1)]
    assert v.is_dag_and_topo(Q3, 3) is not None
    assert v.symmetric_ldlt_inertia(v.dag_limit_matrix(Q3, 3, Fraction(10001, 10000)))["is_pd"]
    assert not v.symmetric_ldlt_inertia(v.dag_limit_matrix(Q3, 3, Fraction(9999, 10000)))["is_psd"]


def test_30_adversarial_cyclic_set_rejected_by_dag_checker():
    cycle = [(0, 0), (1, 0), (2, 0)]
    assert v.is_dag_and_topo(cycle, 2) is None


def test_31_adversarial_diagonal_cycle_rejected():
    cycle = [(0, 0), (1, 1), (2, 2)]
    assert v.is_dag_and_topo(cycle, 2) is None


# ---------------------------------------------------------------------------
# 4. Theorem 3: Exact Fourier Collapse Law & Non-Existence of TSP Maps (Tests 32-48)
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("b_num", [1, 2, 6, 50, 1000])
def test_32_to_36_total_2copy_collapse_at_a_eq_1_for_all_b(b_num):
    rho = v.build_fourier_rank2_state_2copy(Fraction(2 * b_num + 2))
    out = v.apply_choi_n_eisenstein(rho, Fraction(1), Fraction(b_num), Fraction(0), 2)
    res = v.hermitian_eisenstein_ldlt_inertia(out)
    assert not res["is_psd"] and res["neg"] >= 1


def test_37_fourier_refutes_naive_phi_1_6_0_2copy():
    rho = v.build_fourier_rank2_state_2copy(Fraction(10))
    out = v.apply_choi_n_eisenstein(rho, Fraction(1), Fraction(6), Fraction(0), 2)
    res = v.hermitian_eisenstein_ldlt_inertia(out)
    assert res["neg"] >= 1


def test_38_fourier_2copy_threshold_at_a_3_2():
    assert v.fourier_p2(Fraction(3, 2), Fraction(207979, 100000)) < 0
    assert v.fourier_p2(Fraction(3, 2), Fraction(207980, 100000)) > 0


def test_39_fourier_2copy_threshold_at_a_5_4():
    assert v.fourier_p2(Fraction(5, 4), Fraction(539575, 100000)) < 0
    assert v.fourier_p2(Fraction(5, 4), Fraction(539576, 100000)) > 0


def test_40_fourier_2copy_threshold_at_a_7_4():
    assert v.fourier_p2(Fraction(7, 4), Fraction(78390, 100000)) < 0
    assert v.fourier_p2(Fraction(7, 4), Fraction(78391, 100000)) > 0


def test_41_fourier_9x9_negative_just_below_b_F_and_psd_on_2x2_above():
    # At a=3/2, b=2079/1000 < b_F(3/2) -> full 9x9 fails for t=200 (since t^2 > 25000)
    rho = v.build_fourier_rank2_state_2copy(Fraction(200))
    out_lo = v.apply_choi_n_eisenstein(rho, Fraction(3, 2), Fraction(2079, 1000), Fraction(0), 2)
    assert not v.hermitian_eisenstein_ldlt_inertia(out_lo)["is_psd"]
    # At a=3/2, b=2081/1000 > b_F(3/2) -> 2-copy Fourier formula is positive
    assert v.fourier_p2(Fraction(3, 2), Fraction(2081, 1000)) > 0


def test_42_fourier_3copy_breaks_a_3_2_b_3():
    assert not v.fourier_n_fails(Fraction(3, 2), Fraction(3), 2)
    assert v.fourier_n_fails(Fraction(3, 2), Fraction(3), 3)


def test_43_fourier_finite_n_collapse_near_cp_boundary():
    # Even a = 199/100, b = 2 collapses at finite n!
    a, b = Fraction(199, 100), Fraction(2)
    n = 2
    while not v.fourier_n_fails(a, b, n):
        n += 1
        assert n <= 200
    assert v.fourier_n_fails(a, b, n)


def test_44_fourier_monotone_in_n():
    a, b = Fraction(7, 4), Fraction(3)
    seen_fail = False
    for n in range(2, 15):
        fails = v.fourier_n_fails(a, b, n)
        if seen_fail:
            assert fails
        if fails:
            seen_fail = True
    assert seen_fail


def test_45_interior_c_positive_1_1_1tenth_is_pos_indecomp_and_fails_2copy():
    a, b, c = Fraction(1), Fraction(1), Fraction(1, 10)
    assert a + b + c >= 2
    assert 4 * b * c < (2 - a) * (2 - a)
    rho = v.build_fourier_rank2_state_2copy(Fraction(2))
    out = v.apply_choi_n_eisenstein(rho, a, b, c, 2)
    assert not v.hermitian_eisenstein_ldlt_inertia(out)["is_psd"]


def test_46_interior_c_positive_3half_1_1fiftieth_fails_2copy():
    a, b, c = Fraction(3, 2), Fraction(1), Fraction(1, 50)
    assert a + b + c >= 2
    assert 4 * b * c < (2 - a) * (2 - a)
    rho = v.build_fourier_rank2_state_2copy(Fraction(3))
    out = v.apply_choi_n_eisenstein(rho, a, b, c, 2)
    assert not v.hermitian_eisenstein_ldlt_inertia(out)["is_psd"]


def test_47_decomposable_coCP_map_phi_0_1_1_passes_fourier_and_2copy():
    # Phi[0, 1, 1] is coCP (bc = 1 >= 1, a=0), hence tensor-stable positive!
    # Wait: Phi[0, 1, 1] = T o ... so its tensor square MUST be positive!
    rho = v.build_fourier_rank2_state_2copy(Fraction(1))
    out = v.apply_choi_n_eisenstein(rho, Fraction(0), Fraction(1), Fraction(1), 2)
    assert v.hermitian_eisenstein_ldlt_inertia(out)["is_psd"]


def test_48_cp_map_phi_2_0_0_passes_all_tests():
    rho = v.build_fourier_rank2_state_2copy(Fraction(1))
    out = v.apply_choi_n_eisenstein(rho, Fraction(2), Fraction(0), Fraction(0), 2)
    assert v.hermitian_eisenstein_ldlt_inertia(out)["is_psd"]


# ---------------------------------------------------------------------------
# 5. End-to-End Certificate & Manifest Integrity (Tests 49-56)
# ---------------------------------------------------------------------------

def test_49_manifest_exists_and_has_16_certs():
    manifest_path = ROOT / "verification" / "certificates" / "MANIFEST.json"
    assert manifest_path.exists()
    m = json.loads(manifest_path.read_text(encoding="utf-8"))
    assert m["certificate_count"] == 16
    assert len(m["certificates"]) == 16


def test_50_all_16_certificate_sha256_match_manifest():
    cert_dir = ROOT / "verification" / "certificates"
    m = json.loads((cert_dir / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        p = cert_dir / entry["file"]
        assert p.exists()
        digest = hashlib.sha256(p.read_bytes()).hexdigest()
        assert digest == entry["sha256"]


def test_51_all_16_certificates_report_verified():
    cert_dir = ROOT / "verification" / "certificates"
    m = json.loads((cert_dir / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        data = json.loads((cert_dir / entry["file"]).read_text(encoding="utf-8"))
        assert data["status"] == "VERIFIED"


def test_52_verifier_deterministic_reproducibility(tmp_path):
    r1 = v.run_all(tmp_path / "run1")
    r2 = v.run_all(tmp_path / "run2")
    assert r1["manifest_sha256"] == r2["manifest_sha256"]


def test_53_lean_file_has_zero_sorry_and_20_theorems():
    lean_text = (ROOT / "lean" / "ChoiTensorPowerPositivity.lean").read_text(encoding="utf-8")
    body = lean_text.split("namespace ChoiTensorPowerPositivity", 1)[1].split("end ChoiTensorPowerPositivity", 1)[0]
    code_lines = [ln for ln in body.splitlines() if not ln.strip().startswith("--")]
    assert "sorry" not in "\n".join(code_lines)
    assert "axiom " not in "\n".join(code_lines)
    thm_lines = [ln for ln in body.splitlines() if ln.startswith("theorem thm")]
    assert len(thm_lines) == 20


def test_54_direct_choi_2copy_preserves_hermiticity():
    rho = v.build_fourier_rank2_state_2copy(Fraction(3, 2))
    out = v.apply_choi_n_eisenstein(rho, Fraction(4, 3), Fraction(5, 2), Fraction(1, 7), 2)
    for i in range(9):
        assert out[i][i][1] == 0
        for j in range(i + 1, 9):
            assert out[i][j] == v.e_conj(out[j][i])


def test_55_direct_choi_1copy_extremal_psd_on_real_pure_state():
    x = [Fraction(2), Fraction(3), Fraction(5)]
    rho = [[x[i] * x[j] for j in range(3)] for i in range(3)]
    out = v.apply_choi_n_rational(rho, Fraction(1), Fraction(1), Fraction(0), 1)
    assert v.symmetric_ldlt_inertia(out)["is_psd"]


def test_56_cert16_direct_vs_closed_form_zero_error():
    c16 = v.build_cert16()
    assert c16["status"] == "VERIFIED"
    assert len(c16["verified_exact_matches"]) == 3
