import OMAStatements.S_mo_338621

-- Problem: mo-338621
-- Upstream: formal-conjectures statements/mo-338621.lean (declaration OMA.S_mo_338621.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. ring identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_338621.main := by
  intros
  ring
