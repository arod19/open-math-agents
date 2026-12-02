import OMAStatements.S_mo_235777

-- Problem: mo-235777
-- Upstream: formal-conjectures statements/mo-235777.lean (declaration OMA.S_mo_235777.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. I^4 = 1 and the first Bernoulli polynomial is X - 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235777.main := by
  refine ⟨Complex.I_pow_four, ?_⟩
  simp [Polynomial.bernoulli, Finset.sum_range_succ]
  ring
