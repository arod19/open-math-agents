import OMAStatements.S_mo_415921

-- Problem: mo-415921
-- Upstream: formal-conjectures statements/mo-415921.lean (declaration OMA.S_mo_415921.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. polynomial identity by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415921.main := by
  dsimp only
  constructor <;> ring
