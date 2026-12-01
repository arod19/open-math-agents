import OMAStatements.S_mo_253087

-- Problem: mo-253087
-- Upstream: formal-conjectures statements/mo-253087.lean (declaration OMA.S_mo_253087.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The parametrisation lies on the unit sphere (sin^2 + cos^2 twice) and its derivatives follow from the sin and cos derivatives.
-/

theorem OMA.solution : type_of% @OMA.S_mo_253087.main := by
  intro θ t
  refine ⟨?_, by simp, by simp, ?_, ?_, ?_⟩
  · linear_combination Real.sin t ^ 2 * Real.sin_sq_add_cos_sq θ + Real.sin_sq_add_cos_sq t
  · have e : (fun u => deriv (fun s => Real.sin s * Real.cos θ) u) = fun u => Real.cos u * Real.cos θ :=
      funext fun u => ((Real.hasDerivAt_sin u).mul_const (Real.cos θ)).deriv
    rw [e]
    exact ((Real.hasDerivAt_cos t).mul_const (Real.cos θ)).deriv.trans (by ring)
  · have e : (fun u => deriv (fun s => Real.sin s * Real.sin θ) u) = fun u => Real.cos u * Real.sin θ :=
      funext fun u => ((Real.hasDerivAt_sin u).mul_const (Real.sin θ)).deriv
    rw [e]
    exact ((Real.hasDerivAt_cos t).mul_const (Real.sin θ)).deriv.trans (by ring)
  · have e : (fun u => deriv Real.cos u) = fun u => -Real.sin u := funext fun u => (Real.hasDerivAt_cos u).deriv
    rw [e]
    exact (Real.hasDerivAt_sin t).neg.deriv
