import OMAStatements.S_mo_214996

-- Problem: mo-214996
-- Upstream: formal-conjectures statements/mo-214996.lean (declaration OMA.S_mo_214996.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the 3 x 3 determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214996.main := by
  intro a b x
  simp [Matrix.det_fin_three] <;> ring
