import OMAStatements.S_mo_413633

-- Problem: mo-413633
-- Upstream: formal-conjectures statements/mo-413633.lean (declaration OMA.S_mo_413633.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sqrt(va) = v iff va = v^2 iff a = v (v > 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_413633.main := by
  intro a v ha hv
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) hv.le]
  constructor
  · intro h
    have := mul_left_cancel₀ hv.ne' (by linarith : v * a = v * v)
    linarith
  · rintro rfl; ring
