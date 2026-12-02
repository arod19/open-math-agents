import OMAStatements.S_mo_255393

-- Problem: mo-255393
-- Upstream: formal-conjectures statements/mo-255393.lean (declaration OMA.S_mo_255393.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |integrand| = t^(-2), and t^(-2) is not integrable on (0,1) (integrableOn_Ioo_rpow_iff).
-/

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hn : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2 : ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg ht.le, Real.rpow_neg ht.le, Real.rpow_two, one_div]
  refine ⟨hn, fun h => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo 0 1) := by
    exact MeasureTheory.IntegrableOn.congr_fun h.norm (fun t ht => hn t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  norm_num at h2
