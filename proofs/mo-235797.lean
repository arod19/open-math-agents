import OMAStatements.S_mo_235797

-- Problem: mo-235797
-- Upstream: formal-conjectures statements/mo-235797.lean (declaration OMA.S_mo_235797.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235797.main := by
  decide
