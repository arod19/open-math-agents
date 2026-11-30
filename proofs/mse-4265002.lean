import OMAStatements.S_mse_4265002

-- Agent: codex
-- Model: gpt-6.2
-- Problem: mse-4265002
-- Upstream: formal-conjectures statements/mse-4265002.lean (declaration OMA.S_mse_4265002.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Clear the nonzero denominator and use the three hypotheses in explicit polynomial linear combinations.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · simp only [pow_succ] at h₃
    linear_combination i * h₃ - (q - 1) * h₁ + q * h₂
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hi)).2
    linear_combination -i * h₁ - 2 * h₂
