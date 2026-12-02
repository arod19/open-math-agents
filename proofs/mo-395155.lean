import OMAStatements.S_mo_395155

-- Problem: mo-395155
-- Upstream: formal-conjectures statements/mo-395155.lean (declaration OMA.S_mo_395155.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 1x1 matrices are scalars; dim = 1 * 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_395155.main := by
  refine ⟨fun X Y => ?_, by simp [Module.finrank_matrix]⟩
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]
