import OMAStatements.S_mo_413328

-- Problem: mo-413328
-- Upstream: formal-conjectures statements/mo-413328.lean (declaration OMA.S_mo_413328.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Rotation preserves x^2 + y^2; cos and sin at 0 and 2 pi; chain rule.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413328.main := by
  refine ⟨fun t x y => ?_, fun x y => ⟨?_, ?_⟩, ?_, (mul_pos two_pos Real.pi_pos).ne'⟩
  · simp only [OMA.S_mo_413328.flow]
    linear_combination (x ^ 2 + y ^ 2) * Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  · simp [OMA.S_mo_413328.flow]
  · simp [OMA.S_mo_413328.flow]
  · have e : (fun t => (OMA.S_mo_413328.flow t 1 0).2) = fun t => Real.sin (2 * Real.pi * t) := by
      funext t; simp [OMA.S_mo_413328.flow]
    rw [e]
    exact (((hasDerivAt_id' (0:ℝ)).const_mul (2 * Real.pi)).sin).congr_deriv (by simp)
