# Disproof of Sevostyanova's Generating-Set Conjectures for Unitriangular Invariants of Parabolic Nilradicals

**Author:** Lluis Eriksson (December 2026)

This repository contains the complete analytical paper, exact zero-float SymPy/integer verifier, 50-digit `mpmath` numerical cross-check, `pytest -W error` test suite, and Pure-`Init` Lean 4.36.0 formalization refuting both generating-set conjectures of V. Sevostyanova (2012, `arXiv:1203.4899`):

1. **Conjecture A (`conjecture-main`):** refuted for every $p \ge 2$, every $s \ge 3$, and every parabolic block tuple $(n_1, \ldots, n_s)$ with $n_1 \ge p + 1$, $n_2 \ge p + 2$, and $n_3 \ge p$, starting at $(3, 4, 2)$ ($n = 9$).
2. **Conjecture B (`Hyp-small`):** refuted for every $p \ge 3$ and every three-block parabolic $(n_1, n_2, n_3)$ with $n_1 \ge p + 1$, $n_2 \ge p + 2$, and $n_3 \ge p$, starting at $(4, 5, 3)$ ($n = 12$).

Both refutations use the single uniform family of $2p \times 2p$ bordered determinants
$$H^{(p)}_{n_1, \ldots, n_s}(X) = \det \begin{pmatrix} A_{I_0}^{J_0} & 0_{(p-1) \times p} \\ A_{I_1}^{J_0} & (AB)_{I_1}^{K_0} \end{pmatrix}.$$

## Verification Layers

- **Analytical proofs:** `paper/main.tex` (Theorems 1, 2, 3 and Proposition 2).
- **Exact zero-float verifier:** `python scripts/verify_zero_float.py` (AST `(0, 0, 0)`).
- **High-precision numerical cross-check (NOT a proof of exactness):** `python scripts/hp_check.py` (50-dps `mpmath`, max rel. residual $2.93 \times 10^{-50}$).
- **Tests:** `pytest -W error -v`.
- **Parity check:** `python scripts/check_tex_parity.py`.
- **Pure-`Init` Lean 4.36.0 formalization:** `cd lean && lake build && lake env leanchecker --fresh SevostyanovaDisproof && .lake/build/bin/audit_axioms` (11 audited declarations, zero `sorry`, zero `native_decide`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

## License

MIT License, Lluis Eriksson.
