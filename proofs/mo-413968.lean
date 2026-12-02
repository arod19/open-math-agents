import OMAStatements.S_mo_413968

-- Problem: mo-413968
-- Upstream: formal-conjectures statements/mo-413968.lean (declaration OMA.S_mo_413968.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. e^c * (e^(-c/2))^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_413968.main := by
  intro c φ hφ
  dsimp only
  refine ⟨(differentiable_const _).mul hφ, fun z => ?_⟩
  have he : Real.exp c * Real.exp (-c / 2) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show c + (-c / 2 + -c / 2) = 0 by ring, Real.exp_zero]
  calc Real.exp c * ‖(Real.exp (-c / 2) : ℂ) * φ z‖ ^ 2
      = (Real.exp c * Real.exp (-c / 2) ^ 2) * ‖φ z‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
    _ = ‖φ z‖ ^ 2 := by rw [he, one_mul]
