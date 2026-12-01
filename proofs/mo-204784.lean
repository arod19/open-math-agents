import OMAStatements.S_mo_204784

-- Problem: mo-204784
-- Upstream: formal-conjectures statements/mo-204784.lean (declaration OMA.S_mo_204784.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. normSq is nonnegative and vanishes only at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204784.main := by
  intro q₁ q₂ z
  refine ⟨le_add_of_nonneg_left (Complex.normSq_nonneg _), ?_⟩
  constructor
  · intro h
    have h0 : Complex.normSq (q₁ - z) = 0 := by linarith
    rw [Complex.normSq_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  · rintro rfl
    simp
