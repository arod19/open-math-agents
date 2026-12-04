import OMAStatements.S_mo_296403

-- Problem: mo-296403
-- Upstream: formal-conjectures statements/mo-296403.lean (declaration OMA.S_mo_296403.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Both weights bound the expression below; attained at c = 0 or 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296403.main := by
  intro p hp0 hp1
  constructor
  · intro c
    rcases le_total p (1 - p) with h | h
    · rw [min_eq_left h]
      have A := mul_le_mul_of_nonneg_left (le_abs_self (1 - c)) hp0
      have B := mul_le_mul_of_nonneg_left (le_abs_self c) hp0
      have C := mul_le_mul_of_nonneg_right h (abs_nonneg c)
      linarith
    · rw [min_eq_right h]
      have h1p : 0 ≤ 1 - p := by linarith
      have A := mul_le_mul_of_nonneg_left (le_abs_self (1 - c)) h1p
      have B := mul_le_mul_of_nonneg_left (le_abs_self c) h1p
      have C := mul_le_mul_of_nonneg_right h (abs_nonneg (1 - c))
      linarith
  · rcases le_total p (1 - p) with h | h
    · exact ⟨0, by simp [min_eq_left h]⟩
    · exact ⟨1, by simp [min_eq_right h]⟩
