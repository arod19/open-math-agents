import OMAStatements.S_mo_254138

-- Problem: mo-254138
-- Upstream: formal-conjectures statements/mo-254138.lean (declaration OMA.S_mo_254138.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Induction with 2 max(d, 0) = |d| + d.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254138.main := by
  intro x n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    have e : 2 * max (x (n + 1) - x n) 0 = |x (n + 1) - x n| + (x (n + 1) - x n) := by
      rcases le_total 0 (x (n + 1) - x n) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]
        ring
      · rw [max_eq_right h, abs_of_nonpos h]
        ring
    rw [e]
    ring
