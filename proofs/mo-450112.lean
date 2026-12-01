import OMAStatements.S_mo_450112

-- Problem: mo-450112
-- Upstream: formal-conjectures statements/mo-450112.lean (declaration OMA.S_mo_450112.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Explicit quotient of degree 32.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450112.main := by
  refine ⟨-3125 * Polynomial.X ^ 32 + 3125 * Polynomial.X ^ 28 - 4375 * Polynomial.X ^ 24
    + 2750 * Polynomial.X ^ 20 - 2025 * Polynomial.X ^ 16 + 851 * Polynomial.X ^ 12
    - 405 * Polynomial.X ^ 8 + 110 * Polynomial.X ^ 4 - 35, ?_⟩
  unfold OMA.S_mo_450112.approximation
  ring
