"""Pytest verification suite for Sevostyanova (2012, arXiv:1203.4899v2) disproof."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_witness_unitriangular_all_p():
    res = vzf.verify_witness_unitriangular(p_max=8)
    assert len(res) == 7
    assert all(item["h_eval"] == 1 for item in res)


def test_boundary_factorization_p2_symbolic():
    assert vzf.verify_p2_boundary_symbolic() is True


def test_boundary_factorization_int():
    res = vzf.verify_boundary_factorization_int(p_max=6)
    assert all(item["exact_match"] for item in res)


def test_b46_8_identity_and_gauss_irred():
    res = vzf.verify_B46_8_identity_and_gauss_irred()
    assert res["n_terms"] == 64
    assert res["exact_eq_neg_B46_8"] is True
    assert res["strict_ZZ_exquo"] is True
    assert res["gauss_gcd_is_one"] is True
    assert res["coeffs_pm1"] is True
    assert res["irreducible_over_Q"] is True
    assert res["total_degree"] == 6


def test_symbolic_invariance_family():
    res = vzf.verify_symbolic_family()
    assert len(res) == 6
    assert all(item["n_invariant"] for item in res)


def test_source_edge_examples():
    res = vzf.verify_source_edge_examples()
    assert all(res.values())


def test_relaxed_453_pole():
    res = vzf.verify_relaxed_453_pole()
    assert res["N1"] == 0
    assert res["has_pole_at_N1_zero"] is True


def test_exhaustive_342_chains():
    res = vzf.verify_exhaustive_342_chains()
    assert res["total_chains_unfiltered"] == 598713
    assert res["distinct_formal_weights_unfiltered"] == 3058
    assert res["total_chains_posroot_filter"] == 47611
    assert res["distinct_formal_weights_posroot_filter"] == 1409
    assert res["nonzero_nonempty_chains"] == 13
    assert res["distinct_nonzero_chain_weights"] == 12
    assert res["spurious_ordered_two_weight_formal_decomps"] == 100
    assert res["total_profiles_incl_zero"] == 20
    assert res["total_profiles_excl_zero"] == 19
    assert res["distinct_profile_weights"] == 18
    assert res["decomps_from_nonzero_chains"] == 0
    assert res["decomps_from_all_profiles"] == 0


def test_hyp_small_faithful_decomps():
    assert vzf.verify_hyp_small_faithful_weights(
        3, 4, 2, tuple(vzf.expected_weight((3, 4, 2), 2))
    )["decomps"] == 1
    assert vzf.verify_hyp_small_faithful_weights(
        3, 4, 3, tuple(vzf.expected_detAB_weight((3, 4, 3), 3))
    )["decomps"] == 0
    assert vzf.verify_hyp_small_faithful_weights(
        4, 5, 3, tuple(vzf.expected_weight((4, 5, 3), 3))
    )["decomps"] == 0
    assert vzf.verify_hyp_small_faithful_weights(
        4, 6, 3, tuple(vzf.expected_weight((4, 6, 3), 3))
    )["decomps"] == 0
    assert vzf.verify_hyp_small_faithful_weights(
        5, 6, 4, tuple(vzf.expected_weight((5, 6, 4), 4))
    )["decomps"] == 0
    r656 = vzf.verify_hyp_small_faithful_weights(
        6, 5, 6, tuple(vzf.expected_weight((6, 5, 6), 3))
    )
    assert r656["n_extra_cross_block_R"] == 1
    assert r656["decomps"] == 0


def test_results_json_exists_and_consistent():
    p = ROOT / "verification" / "results.json"
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["b46_8_identity"]["exact_eq_neg_B46_8"] is True
    assert data["exhaustive_342_chains"]["decomps_from_nonzero_chains"] == 0
    assert data["hyp_small_faithful_decomps"]["detAB_3_4_3"]["decomps"] == 0
