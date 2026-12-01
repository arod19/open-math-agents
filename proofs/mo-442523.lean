import OMAStatements.S_mo_442523

-- Problem: mo-442523
-- Upstream: formal-conjectures statements/mo-442523.lean (declaration OMA.S_mo_442523.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p = a + bX exactly.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442523.main := by
  intro a b N L ε ha hb hε
  refine ⟨Polynomial.C a + Polynomial.C b * Polynomial.X, fun x => by simp [hε], fun j hj => ?_, ?_⟩
  · have h0 : j ≠ 0 := by omega
    have h1 : j ≠ 1 := by omega
    simp [Polynomial.coeff_C, Polynomial.coeff_X, h0, h1, Ne.symm h1]
  · simp [Finset.sum_range_succ]
    linarith
