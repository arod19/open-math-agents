import OMAStatements.S_mo_339155

-- Problem: mo-339155
-- Upstream: formal-conjectures statements/mo-339155.lean (declaration OMA.S_mo_339155.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. w . (A v) = (w A) . v = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_339155.main := by
  intro n A w b hw hb v hv
  apply hb
  rw [← hv, Matrix.dotProduct_mulVec, hw]
  simp
