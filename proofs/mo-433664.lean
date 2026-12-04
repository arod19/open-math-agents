import OMAStatements.S_mo_433664

-- Problem: mo-433664
-- Upstream: formal-conjectures statements/mo-433664.lean (declaration OMA.S_mo_433664.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. pi sqrt(t(1-t)) -> 0+ as t -> 0+, so its reciprocal -> +inf.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have hg : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hc : Continuous (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, Real.sqrt_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      have : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
      exact Set.mem_Ioi.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr this))
  exact hg.inv_tendsto_nhdsGT_zero.congr fun t => by simp only [Pi.inv_apply, one_div]
