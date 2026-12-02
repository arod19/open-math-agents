import OMAStatements.S_mo_298209

-- Problem: mo-298209
-- Upstream: formal-conjectures statements/mo-298209.lean (declaration OMA.S_mo_298209.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. F is a concave quadratic; the Jensen gap is w(1-w)(a-b)^2/2 > 0 by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_298209.main := by
  intro t a b w hw hw' hab
  dsimp only
  have e : w * a + (1 - w) * b - (w * a + (1 - w) * b) / 2 * 0 = w * a + (1 - w) * b := by ring
  have key : (w * a + (1 - w) * b) * (t - (w * a + (1 - w) * b) / 2) -
      (w * (a * (t - a / 2)) + (1 - w) * (b * (t - b / 2))) = w * (1 - w) * (a - b) ^ 2 / 2 := by ring
  refine ⟨key, ?_⟩
  rw [key]
  have : 0 < (a - b) ^ 2 := by positivity
  have h1 : 0 < 1 - w := by linarith
  positivity
