import OMAStatements.S_mo_327838

-- Problem: mo-327838
-- Upstream: formal-conjectures statements/mo-327838.lean (declaration OMA.S_mo_327838.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the polynomial ((t-a)(t-b))^2, expanded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327838.main := by
  intro a b
  refine ⟨a ^ 2 * b ^ 2, -2 * a * b * (a + b), a ^ 2 + 4 * a * b + b ^ 2, -2 * (a + b), 1, fun t => ?_⟩
  have e : a ^ 2 * b ^ 2 + -2 * a * b * (a + b) * t + (a ^ 2 + 4 * a * b + b ^ 2) * t ^ 2 +
      -2 * (a + b) * t ^ 3 + 1 * t ^ 4 = ((t - a) * (t - b)) ^ 2 := by ring
  rw [e]
  refine ⟨sq_nonneg _, ?_⟩
  rw [pow_eq_zero_iff two_ne_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
