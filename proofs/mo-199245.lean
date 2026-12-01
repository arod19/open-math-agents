import OMAStatements.S_mo_199245

-- Problem: mo-199245
-- Upstream: formal-conjectures statements/mo-199245.lean (declaration OMA.S_mo_199245.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. substituting x = y^2 - 2 gives (y-2)(y+1)^2 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    have h2' := h2
    rw [← h1] at h2'
    have h3 : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h2'
    rcases mul_eq_zero.mp h3 with h | h
    · have hy : y = 2 := by linear_combination h
      left
      exact ⟨by rw [← h1, hy]; norm_num, hy⟩
    · have hy : y = -1 := by
        have h' := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h
        linear_combination h'
      right
      exact ⟨by rw [← h1, hy]; norm_num, hy⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
