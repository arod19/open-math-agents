import OMAStatements.S_mo_430934

-- Problem: mo-430934
-- Upstream: formal-conjectures statements/mo-430934.lean (declaration OMA.S_mo_430934.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the 3x3 Hankel determinants with Matrix.det_fin_three and close by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_430934.main := by
  refine ⟨fun a b s t u v => ?_, ?_⟩
  · simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three] <;> ring
  · simp [OMA.S_mo_430934.hankel, Matrix.det_fin_three]
