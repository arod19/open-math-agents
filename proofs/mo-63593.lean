import OMAStatements.S_mo_63593

-- Problem: mo-63593
-- Upstream: formal-conjectures statements/mo-63593.lean (declaration OMA.S_mo_63593.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the integral is a^2/3 + ab + b^2 by the fundamental theorem; the gap is a^2/12.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  intro a b
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => a ^ 2 * t ^ 3 / 3 + a * b * t ^ 2 + b ^ 2 * t) ((a * x + b) ^ 2) x := by
    intro x _
    have h := ((((hasDerivAt_pow 3 x).const_mul (a ^ 2)).div_const 3).add
      ((hasDerivAt_pow 2 x).const_mul (a * b))).add ((hasDerivAt_id x).const_mul (b ^ 2))
    convert h using 1 <;> first | rfl | (funext t; simp) | (push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  nlinarith [sq_nonneg a]
