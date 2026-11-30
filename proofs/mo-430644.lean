import OMAStatements.S_mo_430644

-- Problem: mo-430644
-- Upstream: formal-conjectures statements/mo-430644.lean (declaration OMA.S_mo_430644.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the 3 x 3 determinant of a rank-two matrix.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring
