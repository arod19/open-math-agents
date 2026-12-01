import OMAStatements.S_mo_215296

-- Problem: mo-215296
-- Upstream: formal-conjectures statements/mo-215296.lean (declaration OMA.S_mo_215296.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The quadratic form is positive since r < 1 (nlinarith on (1 - r)(x^2 + y^2)); the matrix is not symmetric at entry (0,1); the D identity is a rearrangement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215296.main := by
  intro r hr0 hr1
  have pos : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 → 0 < x ^ 2 + y ^ 2 := by
    intro x y hxy
    rcases hxy with h | h
    · have := lt_of_le_of_ne (sq_nonneg x) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg y]
    · have := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg x]
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, ?_, ?_⟩
  · have hp := pos x y hxy
    nlinarith [mul_pos (sub_pos.mpr hr1) hp, mul_nonneg hr0.le (sq_nonneg (x + y))]
  · have hp := pos x y hxy
    nlinarith [mul_pos (sub_pos.mpr hr1) hp, mul_nonneg hr0.le (sq_nonneg (x - y))]
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_215296.R] at h01
    linarith
  · unfold OMA.S_mo_215296.D
    rw [← sub_eq_add_neg, sub_neg_eq_add, add_comm (Real.log (1 + r) ^ 2)]
