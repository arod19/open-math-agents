import OMAStatements.S_mo_314857

-- Problem: mo-314857
-- Upstream: formal-conjectures statements/mo-314857.lean (declaration OMA.S_mo_314857.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u x = c u(c x) for c > 0; let c -> 0+, continuity at 0 gives u x = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_314857.main := by
  intro u hu h x
  have hc : Filter.Tendsto (fun c : ℝ => c • x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have : Filter.Tendsto (fun c : ℝ => c • x) (nhds 0) (nhds ((0 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ht : Filter.Tendsto (fun c : ℝ => c • u (c • x)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0 : ℝ) • u 0)) :=
    (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).smul (hu.tendsto.comp hc)
  have he : (fun _ : ℝ => u x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun c : ℝ => c • u (c • x) := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [h c hc x, smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
  rw [zero_smul] at ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' he) ht
