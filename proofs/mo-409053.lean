import OMAStatements.S_mo_409053

-- Problem: mo-409053
-- Upstream: formal-conjectures statements/mo-409053.lean (declaration OMA.S_mo_409053.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the 3 x 3 determinant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409053.main := by
  intro K _ _ a0 a1 a2 a3 a4 a5
  simp [Matrix.det_fin_three] <;> ring
