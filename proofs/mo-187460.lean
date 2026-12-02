import OMAStatements.S_mo_187460

-- Problem: mo-187460
-- Upstream: formal-conjectures statements/mo-187460.lean (declaration OMA.S_mo_187460.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the integral of 1 over [0, L] is L, so L^2/2 <= C L.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187460.main := by
  intro L C hL
  refine ⟨by ring, fun h => ?_⟩
  simp only [one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  nlinarith
