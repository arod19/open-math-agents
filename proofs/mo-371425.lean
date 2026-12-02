import OMAStatements.S_mo_371425

-- Problem: mo-371425
-- Upstream: formal-conjectures statements/mo-371425.lean (declaration OMA.S_mo_371425.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the ball is the interval (p-r, p+r) of diameter 2r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371425.main := by
  intro p r hr
  rw [Real.ball_eq_Ioo, Real.diam_Ioo (by linarith)]
  field_simp
  ring
