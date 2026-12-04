import OMAStatements.S_mo_247882

-- Problem: mo-247882
-- Upstream: formal-conjectures statements/mo-247882.lean (declaration OMA.S_mo_247882.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each coordinate difference lies in [-1, 1], so its square is at most 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247882.main := by
  refine ⟨fun x y u v h1 h2 h3 h4 h5 h6 h7 h8 => ?_, by norm_num⟩
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (x - u)) (by linarith : (0:ℝ) ≤ 1 + (x - u)),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (y - v)) (by linarith : (0:ℝ) ≤ 1 + (y - v))]
