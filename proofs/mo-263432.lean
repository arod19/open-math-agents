import OMAStatements.S_mo_263432

-- Problem: mo-263432
-- Upstream: formal-conjectures statements/mo-263432.lean (declaration OMA.S_mo_263432.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. nlinarith on the coordinate inequalities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263432.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x - 1 / 2), sq_nonneg (y - 1 / 2)]
  · intro x₁ y₁ x₂ y₂ h1 h2 h3 h4 h5 h6 h7 h8
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x₁ + x₂) (by linarith : (0 : ℝ) ≤ 1 + x₁ - x₂),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - y₁ + y₂) (by linarith : (0 : ℝ) ≤ 1 + y₁ - y₂)]
