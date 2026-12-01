import OMAStatements.S_mo_209075

-- Problem: mo-209075
-- Upstream: formal-conjectures statements/mo-209075.lean (declaration OMA.S_mo_209075.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivative check; m - q = exp(-t)/2 tends to 0; sin and cos are 2 pi periodic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := by
  dsimp only
  refine ⟨fun t => ?_, by simp, fun t => ?_, ?_, ?_⟩
  · exact ((((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add (hasDerivAt_neg t).exp).div_const 2).congr_deriv
      (by ring)
  · simp [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp; norm_num
  · have := Real.tendsto_exp_neg_atTop_nhds_zero.div_const 2
    rw [zero_div] at this
    exact Filter.Tendsto.congr (fun t => by ring) this
