import OMAStatements.S_mo_47076

-- Problem: mo-47076
-- Upstream: formal-conjectures statements/mo-47076.lean (declaration OMA.S_mo_47076.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |2Sab| <= H(a^2+b^2); pick the sign so that Q -+ T lies between 0 and Q + uT.
-/

theorem OMA.solution : type_of% @OMA.S_mo_47076.main := by
  intro H S u a b hS hu h
  have hH : 0 ≤ H := (abs_nonneg S).trans hS
  have hT : |2 * S * a * b| ≤ H * (a ^ 2 + b ^ 2) := by
    have e : |2 * S * a * b| = 2 * (|S| * (|a| * |b|)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
    rw [e]
    have h1 : |S| * (|a| * |b|) ≤ H * (|a| * |b|) := mul_le_mul_of_nonneg_right hS (by positivity)
    have h2 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
      nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hH]
  rw [abs_le] at h hT hu
  rcases le_total 0 (2 * S * a * b) with hT0 | hT0
  · right
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + u) hT0]
  · left
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith : (0 : ℝ) ≤ -(2 * S * a * b))]
