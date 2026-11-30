import OMAStatements.S_mo_302806

-- Problem: mo-302806
-- Upstream: formal-conjectures statements/mo-302806.lean (declaration OMA.S_mo_302806.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cosh^2 - sinh^2 = 1; addition formulas.
-/

theorem OMA.solution : type_of% @OMA.S_mo_302806.main := by
  intro t s x y
  refine ⟨by linear_combination (x ^ 2 - y ^ 2) * Real.cosh_sq_sub_sinh_sq t, ?_, ?_⟩
  · rw [Real.cosh_add, Real.sinh_add]; ring
  · rw [Real.cosh_add, Real.sinh_add]; ring
