import OMAStatements.S_mo_135078

-- Problem: mo-135078
-- Upstream: formal-conjectures statements/mo-135078.lean (declaration OMA.S_mo_135078.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. integral_exp_mul_complex; the constant integral is T.
-/

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨fun a ha T => ?_, fun T => ?_⟩
  · rw [integral_exp_mul_complex ha]
    simp
  · simp
