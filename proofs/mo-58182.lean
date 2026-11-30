import OMAStatements.S_mo_58182

-- Problem: mo-58182
-- Upstream: formal-conjectures statements/mo-58182.lean (declaration OMA.S_mo_58182.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp(kc) = (exp c)^k; geom_sum_Ico.
-/

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  simp_rw [Complex.exp_nat_mul]
  exact geom_sum_Ico hc (by omega)
