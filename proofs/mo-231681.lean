import OMAStatements.S_mo_231681

-- Problem: mo-231681
-- Upstream: formal-conjectures statements/mo-231681.lean (declaration OMA.S_mo_231681.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite computation (decide).
-/

theorem OMA.solution : type_of% @OMA.S_mo_231681.main := by
  decide
