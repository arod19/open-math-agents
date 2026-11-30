import OMAStatements.S_mse_2069657

-- Problem: mse-2069657
-- Upstream: formal-conjectures statements/mse-2069657.lean (declaration OMA.S_mse_2069657.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. clear denominators: j a(1-a) = 432; d solves d^2 + (k/432) d + 1 = 0 with the square root identity.
-/

theorem OMA.solution : type_of% @OMA.S_mse_2069657.main := by
  refine ⟨fun a j ha h => ?_, fun k hk => ?_⟩
  · rw [div_eq_div_iff ha (by norm_num)] at h
    have hj0 : j ≠ 0 := by
      rintro rfl
      norm_num at h
    rw [eq_div_iff hj0]
    linear_combination (4 : ℝ) * h
  · have hD : 0 ≤ 4 * k ^ 2 - 1728 ^ 2 := by nlinarith
    set s := Real.sqrt (4 * k ^ 2 - 1728 ^ 2) with hsdef
    have hs : s ^ 2 = 4 * k ^ 2 - 1728 ^ 2 := Real.sq_sqrt hD
    have hslt : s < -2 * k := by
      rw [hsdef, Real.sqrt_lt' (by linarith)]
      nlinarith
    have hdk : OMA.S_mse_2069657.d k = -(2 * k + s) / 1728 := by
      unfold OMA.S_mse_2069657.d
      rw [← hsdef]
    have hpos : 0 < OMA.S_mse_2069657.d k := by
      rw [hdk]
      apply div_pos <;> linarith
    have hq : (OMA.S_mse_2069657.d k) ^ 2 + (k / 432) * OMA.S_mse_2069657.d k + 1 = 0 := by
      rw [hdk]
      linear_combination (1 / 1728 ^ 2 : ℝ) * hs
    refine ⟨hpos, hq, ?_⟩
    have hd0 := hpos.ne'
    calc OMA.S_mse_2069657.d k + (OMA.S_mse_2069657.d k)⁻¹
        = ((OMA.S_mse_2069657.d k) ^ 2 + (k / 432) * OMA.S_mse_2069657.d k + 1) /
            OMA.S_mse_2069657.d k - k / 432 := by
          field_simp
          ring
      _ = -k / 432 := by
          rw [hq]
          ring
