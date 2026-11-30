import OMAStatements.S_mo_394425

-- Problem: mo-394425
-- Upstream: formal-conjectures statements/mo-394425.lean (declaration OMA.S_mo_394425.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x^(3n) = (x^n)^3 and y^(2n) = (y^n)^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394425.main := by
  intro K _ n x y b
  refine ⟨fun h => by rw [h, ← pow_mul, mul_comm n 3], fun h => by rw [h, ← pow_mul, mul_comm n 2]; ring⟩
