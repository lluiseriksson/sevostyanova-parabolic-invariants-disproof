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
    for bad in ["--", "\u2014", "\u2013"]:
        # Allow --fresh inside leanchecker flag and CLI flags
        cleaned = tex.replace("leanchecker --fresh", "leanchecker FRESH")
        assert bad not in cleaned, f"Forbidden dash {repr(bad)} found in paper/main.tex"

    # Author spelling check
    assert "Lluis Eriksson" in tex
    assert "Lluís" not in tex

    # Exact parity against results.json
    assert f"{data['exhaustive_342_chains']['total_chains']:,}".replace(",", "{,}") in tex
    assert f"{data['exhaustive_342_chains']['valid_cond4_pairs']:,}".replace(",", "{,}") in tex
    assert f"{data['exhaustive_342_chains']['distinct_chain_weights']:,}".replace(",", "{,}") in tex
    assert f"({data['b13_8_identity']['n_terms']}" in tex or f"${data['b13_8_identity']['n_terms']}$-term" in tex
    assert f"deg {data['b13_8_identity']['total_degree']}" in tex
    assert f"{len(data['symbolic_family'])} symbolic cases" in tex

    # Exact parity of audited Lean declarations
    decls = re.findall(r"#print axioms\s+(\S+)", audit)
    assert len(decls) == 11, f"Expected 11 audited declarations, got {len(decls)}"
    for d in decls:
        escaped = d.replace("_", r"\_")
        assert escaped in tex, f"Missing Lean declaration {d} in paper/main.tex"

    # Verify Lean source code (excluding comments) has zero sorry/admit/native_decide/axiom
    lean_src = (ROOT / "lean" / "SevostyanovaDisproof.lean").read_text(encoding="utf-8")
    lean_code = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
    lean_code = re.sub(r"--.*$", "", lean_code, flags=re.M)
    for tok in ["sorry", "admit", "native_decide", "axiom "]:
        assert not re.search(rf"\b{re.escape(tok.strip())}\b", lean_code) if tok != "axiom " else tok not in lean_code, (
            f"Forbidden Lean token {tok!r} found!"
        )

    # Verify no hardcoded git commit SHAs or false claims
    for forbidden in ["axiom-free", "proves exactness", "completely self-contained analytical proof"]:
        assert forbidden.lower() not in tex.lower(), f"Forbidden wording: {forbidden!r}"

    print(f"check_tex_parity.py: PASS | AST={ast_tuple} | Lean decls={len(decls)}")


if __name__ == "__main__":
    main()
