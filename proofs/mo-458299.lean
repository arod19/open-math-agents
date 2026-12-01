import OMAStatements.S_mo_458299

-- Problem: mo-458299
-- Upstream: formal-conjectures statements/mo-458299.lean (declaration OMA.S_mo_458299.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand both sides over Fin 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458299.main := by
  intro T
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring
