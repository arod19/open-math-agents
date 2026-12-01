import OMAStatements.S_mo_254545

-- Problem: mo-254545
-- Upstream: formal-conjectures statements/mo-254545.lean (declaration OMA.S_mo_254545.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. tau^2 + (-a) xi^2 = 0 with both terms nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have hn : 0 ≤ (-a) * ξ ^ 2 := mul_nonneg (by linarith) (sq_nonneg ξ)
  have h1 : τ ^ 2 = 0 := by nlinarith [sq_nonneg τ]
  have h3 : (-a) * ξ ^ 2 = 0 := by nlinarith [sq_nonneg τ]
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 (by linarith)
  · exact ⟨(pow_eq_zero_iff two_ne_zero).mp h1, (pow_eq_zero_iff two_ne_zero).mp h4⟩
