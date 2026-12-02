import OMAStatements.S_mo_239046

-- Problem: mo-239046
-- Upstream: formal-conjectures statements/mo-239046.lean (declaration OMA.S_mo_239046.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sinh r = 2 sinh(r/2) cosh(r/2), so the ratio is cosh(r/2)^(-4) -> 0.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_239046.main := by
  have hc : Tendsto (fun r : ℝ => Real.cosh (r / 2)) atTop atTop := by
    refine tendsto_atTop_mono (fun r => ?_)
      ((Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).atTop_div_const
        (by norm_num : (0 : ℝ) < 2))
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(r / 2))
    simp only [Function.comp, id]
    linarith
  have hinv : Tendsto (fun r : ℝ => (Real.cosh (r / 2))⁻¹ ^ 4) atTop (𝓝 0) := by
    have := (hc.inv_tendsto_atTop).pow 4
    simpa using this
  have heq : (fun r : ℝ => (2 * Real.sinh (r / 2) / Real.sinh r) ^ 4) =ᶠ[atTop]
      fun r => (Real.cosh (r / 2))⁻¹ ^ 4 := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hs : Real.sinh (r / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
    have hc0 : Real.cosh (r / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have hsr : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
      have := Real.sinh_two_mul (r / 2)
      rwa [show 2 * (r / 2) = r by ring] at this
    rw [hsr]
    congr 1
    field_simp
  exact hinv.congr' heq.symm
