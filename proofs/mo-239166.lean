import OMAStatements.S_mo_239166

-- Problem: mo-239166
-- Upstream: formal-conjectures statements/mo-239166.lean (declaration OMA.S_mo_239166.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. divisors 6 = {1,2,3,6}; expand both finite sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239166.main := by
  intro a
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide]
  simp [Finset.sum_range_succ]
  ring
