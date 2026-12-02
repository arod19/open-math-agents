import OMAStatements.S_mo_76592

-- Problem: mo-76592
-- Upstream: formal-conjectures statements/mo-76592.lean (declaration OMA.S_mo_76592.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. norm >= real part = sum of cos(theta_i), and cos t >= 1 - |t|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76592.main := by
  intro α _ S θ
  have hc : ∀ t : ℝ, 1 - |t| ≤ Real.cos t := by
    intro t
    by_cases h : |t| ≤ 2
    · have := Real.one_sub_sq_div_two_le_cos (x := t)
      nlinarith [sq_abs t, abs_nonneg t, mul_nonneg (abs_nonneg t) (sub_nonneg.2 h)]
    · linarith [Real.neg_one_le_cos t]
  calc (S.card : ℝ) - ∑ i ∈ S, |θ i| = ∑ i ∈ S, (1 - |θ i|) := by
        rw [Finset.sum_sub_distrib]; simp
    _ ≤ ∑ i ∈ S, Real.cos (θ i) := Finset.sum_le_sum fun i _ => hc _
    _ = (∑ i ∈ S, Complex.exp (Complex.I * θ i)).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    _ ≤ _ := Complex.re_le_norm _
