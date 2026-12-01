import OMAStatements.S_mo_316613

-- Problem: mo-316613
-- Upstream: formal-conjectures statements/mo-316613.lean (declaration OMA.S_mo_316613.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 9 good - 5 total = m (9 m - 5) >= 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316613.main := by
  intro m hm
  dsimp only
  have h := mul_nonneg (by linarith : (0:ℝ) ≤ m) (by linarith : (0:ℝ) ≤ 9 * m - 5)
  constructor
  · ring
  · nlinarith [h]
