import OMAStatements.S_mo_463784

-- Problem: mo-463784
-- Upstream: formal-conjectures statements/mo-463784.lean (declaration OMA.S_mo_463784.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Polynomial identity, by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_463784.main := by
  intro t
  ring
