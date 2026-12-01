import OMAStatements.S_mo_450524

-- Problem: mo-450524
-- Upstream: formal-conjectures statements/mo-450524.lean (declaration OMA.S_mo_450524.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integrand is the constant exp(-l t)|x-y|; a probability measure integrates a constant to itself.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450524.main := by
  intro Ω _ μ _ Z ell t x y
  have h : ∀ ω, |(Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω)| =
      Real.exp (-ell * t) * |x - y| := by
    intro ω
    rw [show (Real.exp (-ell * t) * x + Z ω) - (Real.exp (-ell * t) * y + Z ω) =
      Real.exp (-ell * t) * (x - y) by ring, abs_mul, abs_of_pos (Real.exp_pos _)]
  simp only [h]
  simp
