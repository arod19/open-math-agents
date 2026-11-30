import OMAStatements.S_mo_194855

-- Problem: mo-194855
-- Upstream: formal-conjectures statements/mo-194855.lean (declaration OMA.S_mo_194855.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the kernel checks all six permutations by decide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194855.main := by
  decide
