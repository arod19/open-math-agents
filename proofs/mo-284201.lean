import OMAStatements.S_mo_284201

-- Problem: mo-284201
-- Upstream: formal-conjectures statements/mo-284201.lean (declaration OMA.S_mo_284201.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The difference is t (q - r), whose norm is t |q - r|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284201.main := by
  intro n p q r t ht
  rw [dist_eq_norm, dist_eq_norm]
  have e : p + t • (q - p) - (p + t • (r - p)) = t • (q - r) := by
    simp only [smul_sub]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
