import OMAStatements.S_mo_228147

-- Problem: mo-228147
-- Upstream: formal-conjectures statements/mo-228147.lean (declaration OMA.S_mo_228147.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Both sides are r^6 times the same equation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228147.main := by
  intro K _ r b c x y hr
  have h6 : r ^ 6 ≠ 0 := pow_ne_zero _ hr
  constructor
  · intro h
    apply mul_left_cancel₀ h6
    linear_combination h
  · intro h
    linear_combination r ^ 6 * h
