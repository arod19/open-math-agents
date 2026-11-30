import OMAStatements.S_mo_239833

-- Problem: mo-239833
-- Upstream: formal-conjectures statements/mo-239833.lean (declaration OMA.S_mo_239833.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The shift adds the integer a, which fract ignores.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239833.main := by
  intro a q x b hq
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have e : (a : ℝ) / q * (x + q) + b = ((a : ℝ) / q * x + b) + ((a : ℤ) : ℝ) := by
    rw [mul_add, div_mul_cancel₀ (a : ℝ) hq']
    ring
  rw [e, Int.fract_add_intCast]
