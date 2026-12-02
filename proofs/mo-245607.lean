import OMAStatements.S_mo_245607

-- Problem: mo-245607
-- Upstream: formal-conjectures statements/mo-245607.lean (declaration OMA.S_mo_245607.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. max x 0 - max (-x) 0 = x and max y 0 + max (-y) 0 = |y|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_245607.main := by
  intro a b c t x
  have hx : max x 0 - max (-x) 0 = x := by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hy : max (x - t) 0 + max (t - x) 0 = |x - t| := by
    rcases le_total 0 (x - t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  linear_combination a * hx + c * hy
