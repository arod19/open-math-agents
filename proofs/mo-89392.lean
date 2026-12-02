import OMAStatements.S_mo_89392

-- Problem: mo-89392
-- Upstream: formal-conjectures statements/mo-89392.lean (declaration OMA.S_mo_89392.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the four signed sums add to 0 and have squares summing to 4; if all were below sqrt3/3 the slack terms contradict this.
-/

theorem OMA.solution : type_of% @OMA.S_mo_89392.main := by
  intro x y z s h hs hs2
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  have b1 : 0 < s / 3 - (x + y + z) := by linarith
  have b2 : 0 < s / 3 - (x - y - z) := by linarith
  have b3 : 0 < s / 3 - (-x + y - z) := by linarith
  have b4 : 0 < s / 3 - (-x - y + z) := by linarith
  nlinarith [mul_pos b1 b2, mul_pos b1 b3, mul_pos b1 b4, mul_pos b2 b3, mul_pos b2 b4, mul_pos b3 b4]
