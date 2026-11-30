import OMAStatements.S_mo_316629

-- Problem: mo-316629
-- Upstream: formal-conjectures statements/mo-316629.lean (declaration OMA.S_mo_316629.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sqrt y^-1 * x * sqrt y^-1 = x / y, so the log is log x - log y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316629.main := by
  intro x y hx hy
  have h1 : (Real.sqrt y)⁻¹ * x * (Real.sqrt y)⁻¹ = x / y := by
    calc (Real.sqrt y)⁻¹ * x * (Real.sqrt y)⁻¹ = x * (Real.sqrt y * Real.sqrt y)⁻¹ := by
          rw [mul_inv]; ring
      _ = x / y := by rw [Real.mul_self_sqrt hy.le, div_eq_mul_inv]
  rw [h1, Real.log_div hx.ne' hy.ne']
