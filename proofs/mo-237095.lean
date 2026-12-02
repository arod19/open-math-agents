import OMAStatements.S_mo_237095

-- Problem: mo-237095
-- Upstream: formal-conjectures statements/mo-237095.lean (declaration OMA.S_mo_237095.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. chain rule twice; cos and sin are periodic under n * 2pi.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237095.main := by
  intro n x
  have dc : deriv (fun t => Real.cos ((n : ℝ) * t)) = fun t => -Real.sin ((n : ℝ) * t) * ((n : ℝ) * 1) :=
    funext fun t => ((hasDerivAt_id' t).const_mul (n : ℝ)).cos.deriv
  have ds : deriv (fun t => Real.sin ((n : ℝ) * t)) = fun t => Real.cos ((n : ℝ) * t) * ((n : ℝ) * 1) :=
    funext fun t => ((hasDerivAt_id' t).const_mul (n : ℝ)).sin.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dc]
    exact (((hasDerivAt_id' x).const_mul (n : ℝ)).sin.neg.mul_const ((n : ℝ) * 1)).deriv.trans (by ring)
  · rw [ds]
    exact (((hasDerivAt_id' x).const_mul (n : ℝ)).cos.mul_const ((n : ℝ) * 1)).deriv.trans (by ring)
  · rw [mul_add, Real.cos_add_nat_mul_two_pi]
  · rw [mul_add, Real.sin_add_nat_mul_two_pi]
