import OMAStatements.S_mo_382398

-- Problem: mo-382398
-- Upstream: formal-conjectures statements/mo-382398.lean (declaration OMA.S_mo_382398.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integral of a nonnegative integrand over [0,t] is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hx
  have h : 0 ≤ ∫ s in (0:ℝ)..t, K t s * F (x s) :=
    intervalIntegral.integral_nonneg ht (fun s hs => mul_nonneg (hK s hs) (hF s hs))
  linarith
