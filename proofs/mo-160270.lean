import OMAStatements.S_mo_160270

-- Problem: mo-160270
-- Upstream: formal-conjectures statements/mo-160270.lean (declaration OMA.S_mo_160270.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Frobenius: the sum of p-th powers is the p-th power of the sum, and the ring has no zero divisors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160270.main := by
  intro p _ n f
  rw [← sum_pow_char]
  exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero
