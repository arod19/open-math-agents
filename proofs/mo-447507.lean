import OMAStatements.S_mo_447507

-- Problem: mo-447507
-- Upstream: formal-conjectures statements/mo-447507.lean (declaration OMA.S_mo_447507.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite verification over ZMod 7 by decide
-/

theorem OMA.solution : type_of% @OMA.S_mo_447507.main := by
  decide
