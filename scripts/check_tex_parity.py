"""Parity check parsing real claims in paper/main.tex against verification/results.json and Lean."""

from __future__ import annotations

import ast
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def check_ast_zero_float() -> tuple[int, int, int]:
    path = ROOT / "scripts" / "verify_zero_float.py"
    src = path.read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name) and fn.id in {"float", "complex"}:
                float_calls += 1
            elif isinstance(fn, ast.Attribute) and fn.attr in {"float", "evalf", "n"}:
                float_calls += 1
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            mod = getattr(node, "module", "") or ""
            names = [a.name for a in node.names]
            if any(x in {"numpy", "scipy", "mpmath", "math"} for x in [mod] + names):
                float_imports += 1
    assert (float_lits, float_calls, float_imports) == (0, 0, 0), (
        f"AST float violation: {(float_lits, float_calls, float_imports)}"
    )
    return (float_lits, float_calls, float_imports)


def main() -> None:
    ast_tuple = check_ast_zero_float()
    data = json.loads((ROOT / "verification" / "results.json").read_text(encoding="utf-8"))
    tex = (ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    audit = (ROOT / "lean" / "AuditAxioms.lean").read_text(encoding="utf-8")

    # Zero forbidden dashes
    cleaned = tex.replace("leanchecker --fresh", "leanchecker FRESH")
    for bad in ["--", "\u2014", "\u2013"]:
        assert bad not in cleaned, f"Forbidden dash {repr(bad)} found in paper/main.tex"

    # Author spelling check
    assert "Lluis Eriksson" in tex
    assert "Llu\u00eds" not in tex

    # Exact parity against results.json
    c = data["exhaustive_342_chains"]
    for key in [
        "valid_cond4_pairs",
        "total_chains_unfiltered",
        "distinct_formal_weights_unfiltered",
        "total_chains_posroot_filter",
        "distinct_formal_weights_posroot_filter",
        "nonzero_nonempty_chains",
        "distinct_nonzero_chain_weights",
        "spurious_ordered_two_weight_formal_decomps",
        "total_profiles_incl_zero",
        "total_profiles_excl_zero",
        "distinct_profile_weights",
    ]:
        val_fmt = f"{c[key]:,}".replace(",", "{,}")
        assert val_fmt in tex, f"Missing {key}={val_fmt} in paper/main.tex"
    assert c["decomps_from_nonzero_chains"] == 0
    assert c["decomps_from_all_profiles"] == 0

    b = data["b46_8_identity"]
    assert f"{b['n_terms']} terms" in tex
    assert f"deg {b['total_degree']}" in tex
    assert f"{len(data['symbolic_family'])} symbolic cases" in tex
    assert "-B_{4,6}^8" in tex
    assert "B_{1,3}^8" not in tex
    assert "L_{(3,8)}" not in tex
    assert "L_{(4,8)}" in tex
    assert "det(H^{(p)})" not in tex

    # Exact parity of audited Lean declarations
    decls = re.findall(r"#print axioms\s+(\S+)", audit)
    assert len(decls) == 12, f"Expected 12 audited declarations, got {len(decls)}"
    for d in decls:
        escaped = d.replace("_", r"\_")
        assert escaped in tex, f"Missing Lean declaration {d} in paper/main.tex"

    # Verify Lean source code (excluding comments) has zero sorry/admit/native_decide/axiom
    lean_src = (ROOT / "lean" / "SevostyanovaDisproof.lean").read_text(encoding="utf-8")
    lean_code = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    lean_code = re.sub(r"--.*$", "", lean_code, flags=re.M)
    for tok in ["sorry", "admit", "native_decide", "axiom "]:
        if tok != "axiom ":
            assert not re.search(rf"\b{re.escape(tok.strip())}\b", lean_code), (
                f"Forbidden Lean token {tok!r} found!"
            )
        else:
            assert tok not in lean_code, f"Forbidden Lean token {tok!r} found!"

    # Verify no forbidden overclaims
    for forbidden in ["axiom-free", "proves exactness", "completely self-contained analytical proof"]:
        assert forbidden.lower() not in tex.lower(), f"Forbidden wording: {forbidden!r}"

    print(f"check_tex_parity.py: PASS | AST={ast_tuple} | Lean decls={len(decls)}")


if __name__ == "__main__":
    main()
