import OMAStatements.S_mo_307496

-- Problem: mo-307496
-- Upstream: formal-conjectures statements/mo-307496.lean (declaration OMA.S_mo_307496.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. ring identity; the sign of 1 - x^2 follows from |x| vs 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307496.main := by
  intro x y
  refine ⟨by ring, fun h => ?_, fun h => ?_⟩
  · have : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    exact mul_nonneg (sq_nonneg x) (by linarith)
  · have : 1 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
