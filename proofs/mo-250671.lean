import OMAStatements.S_mo_250671

-- Problem: mo-250671
-- Upstream: formal-conjectures statements/mo-250671.lean (declaration OMA.S_mo_250671.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 4 = 0 in ZMod 4, and squares mod 4 are 0 or 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, zero_mul, sub_zero]
  generalize (b : ZMod 4) = y
  revert y
  decide
