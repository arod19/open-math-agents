import OMAStatements.S_mo_438422

-- Problem: mo-438422
-- Upstream: formal-conjectures statements/mo-438422.lean (declaration OMA.S_mo_438422.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (x - y)^2 < (x + y)^2 for x, y > 0, and exp is increasing and positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438422.main := by
  intro x y t hx hy ht
  unfold OMA.S_mo_438422.G
  have hk : 0 < (Real.sqrt (4 * Real.pi * t))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht))
  have he : Real.exp (-((x + y) ^ 2) / (4 * t)) ≤ Real.exp (-((x - y) ^ 2) / (4 * t)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by linarith)
    nlinarith [mul_pos hx hy]
  have hp := Real.exp_pos (-((x + y) ^ 2) / (4 * t))
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left he hk.le]
  · nlinarith [mul_pos hk hp]
