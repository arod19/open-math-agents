import OMAStatements.S_mo_303926

-- Problem: mo-303926
-- Upstream: formal-conjectures statements/mo-303926.lean (declaration OMA.S_mo_303926.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. derivatives of sin and cos; sin^2 + cos^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303926.main := by
  intro a b t
  have hf : OMA.S_mo_303926.f a b = fun t => a * Real.cos t + b * Real.sin t := rfl
  have hfp : OMA.S_mo_303926.fp a b = fun t => -a * Real.sin t + b * Real.cos t := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hf]
    exact (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv
      (by simp only [OMA.S_mo_303926.fp]; ring)
  · rw [hfp]
    exact (((Real.hasDerivAt_sin t).const_mul (-a)).add ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv
      (by simp only [OMA.S_mo_303926.f]; ring)
  · simp only [OMA.S_mo_303926.f, OMA.S_mo_303926.fp]
    linear_combination (-(a ^ 2 + b ^ 2)) * Real.sin_sq_add_cos_sq t
