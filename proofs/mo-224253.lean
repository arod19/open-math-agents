import OMAStatements.S_mo_224253

-- Problem: mo-224253
-- Upstream: formal-conjectures statements/mo-224253.lean (declaration OMA.S_mo_224253.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check over Fin 5^4 (decide).
-/

theorem OMA.solution : type_of% @OMA.S_mo_224253.main := by
  decide
