import OMAStatements.S_mo_423399

-- Problem: mo-423399
-- Upstream: formal-conjectures statements/mo-423399.lean (declaration OMA.S_mo_423399.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand: 12 x^2 h^2 + 2 h^4 over h^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423399.main := by
  intro x h hh
  rw [div_eq_iff (pow_ne_zero 2 hh)]
  ring
