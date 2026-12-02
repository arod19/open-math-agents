import OMAStatements.S_mo_236813

-- Problem: mo-236813
-- Upstream: formal-conjectures statements/mo-236813.lean (declaration OMA.S_mo_236813.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. near n eps the first derivative is (n-1)/E - 1, so the second is -(n-1)/E^2; |.| = (n-1)/(n^2 eps^2) <= 1/(n eps^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_236813.main := by
  intro n ε hn hε
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hp : 0 < (n : ℝ) * ε := mul_pos hn0 hε
  have hev : deriv (fun E : ℝ => ((n : ℝ) - 1) * Real.log E - E) =ᶠ[nhds ((n : ℝ) * ε)]
      fun E => ((n : ℝ) - 1) * E⁻¹ - 1 := by
    filter_upwards [lt_mem_nhds hp] with E hE
    exact (((Real.hasDerivAt_log hE.ne').const_mul _).sub (hasDerivAt_id' E)).deriv
  have h2 : HasDerivAt (fun E : ℝ => ((n : ℝ) - 1) * E⁻¹ - 1)
      (((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹)) ((n : ℝ) * ε) :=
    ((hasDerivAt_inv hp.ne').const_mul _).sub_const 1
  rw [hev.deriv_eq, h2.deriv]
  refine ⟨by ring, ?_⟩
  rw [show ((n : ℝ) - 1) * (-(((n : ℝ) * ε) ^ 2)⁻¹) = -(((n : ℝ) - 1) / ((n : ℝ) * ε) ^ 2) by ring,
    abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hn0 (mul_pos hε hε)]
