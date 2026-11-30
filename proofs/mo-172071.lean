import OMAStatements.S_mo_172071

-- Problem: mo-172071
-- Upstream: formal-conjectures statements/mo-172071.lean (declaration OMA.S_mo_172071.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. evaluation, monicity, and the quadratic discriminant formula.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172071.main := by
  have hdeg : OMA.S_mo_172071.P.degree = 2 := by
    unfold OMA.S_mo_172071.P
    compute_degree!
  refine ⟨by simp [OMA.S_mo_172071.P], by simp [OMA.S_mo_172071.P], ?_,
    by simp [OMA.S_mo_172071.Q], by simp [OMA.S_mo_172071.Q, Polynomial.coeff_one], ?_⟩
  · unfold OMA.S_mo_172071.Q
    simpa using Polynomial.monic_X_sub_C (1 : ℚ)
  · rw [Polynomial.discr_of_degree_eq_two hdeg]
    simp [OMA.S_mo_172071.P, Polynomial.coeff_X, Polynomial.coeff_X_pow]
