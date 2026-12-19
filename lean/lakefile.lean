import Lake
open Lake DSL

package «sevostyanova-disproof» where
  moreLeanArgs := #["-DwarningAsError=true"]

lean_lib «SevostyanovaDisproof» where
  roots := #[`SevostyanovaDisproof]

@[default_target]
lean_exe «audit_axioms» where
  root := `AuditAxioms
