import OMAStatements.S_mo_421938

-- Problem: mo-421938
-- Upstream: formal-conjectures statements/mo-421938.lean (declaration OMA.S_mo_421938.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. k 0 y = 0 by symmetry; (x-y)^2 < (x+y)^2 for x, y > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421938.main := by
  intro x y t hx hy ht
  dsimp only
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨by rw [zero_sub, zero_add, neg_sq, sub_self, zero_div], div_pos ?_ hs⟩
  rw [sub_pos, Real.exp_lt_exp, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_pos hx hy]
