"""Pytest verification suite for Sevostyanova (2012) disproof."""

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
    assert all(item["det"] == 1 for item in res)


def test_boundary_factorization_p2_symbolic():
    assert vzf.verify_p2_boundary_symbolic() is True


def test_boundary_factorization_int():
    res = vzf.verify_boundary_factorization_int(p_max=6)
    assert all(item["exact_match"] for item in res)


def test_b13_8_identity_and_irreducibility():
    res = vzf.verify_B13_identity()
    assert res["n_terms"] == 64
    assert res["exact_eq_B13_8"] is True
    assert res["irreducible_over_Q"] is True
    assert res["total_degree"] == 6


def test_symbolic_invariance_family():
    res = vzf.verify_symbolic_family()
    assert all(item["n_invariant"] for item in res)


def test_exhaustive_342_chains():
    res = vzf.verify_exhaustive_342_chains()
    assert res["decomps_from_valid_chains"] == 0
    assert res["decomps_from_all_profiles"] == 0


def test_hyp_small_decomps():
    assert vzf.verify_hyp_small_weights(3, 4, 2, 2, relaxed=False) == 1
    assert vzf.verify_hyp_small_weights(4, 5, 3, 3, relaxed=False) == 0
    assert vzf.verify_hyp_small_weights(4, 6, 3, 3, relaxed=False) == 0
    assert vzf.verify_hyp_small_weights(5, 6, 4, 4, relaxed=False) == 0
    assert vzf.verify_hyp_small_weights(4, 5, 3, 3, relaxed=True) == 1
    assert vzf.verify_hyp_small_weights(4, 6, 3, 3, relaxed=True) == 0


def test_results_json_exists_and_consistent():
    p = ROOT / "verification" / "results.json"
    assert p.exists()
    data = json.loads(p.read_text(encoding="utf-8"))
    assert data["b13_8_identity"]["n_terms"] == 64
    assert data["exhaustive_342_chains"]["decomps_from_valid_chains"] == 0
