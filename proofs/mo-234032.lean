import OMAStatements.S_mo_234032

-- Problem: mo-234032
-- Upstream: formal-conjectures statements/mo-234032.lean (declaration OMA.S_mo_234032.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check over all 2x2 Boolean matrices (decide).
-/

theorem OMA.solution : type_of% @OMA.S_mo_234032.main := by
  decide
