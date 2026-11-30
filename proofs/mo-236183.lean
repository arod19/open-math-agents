import OMAStatements.S_mo_236183

-- Problem: mo-236183
-- Upstream: formal-conjectures statements/mo-236183.lean (declaration OMA.S_mo_236183.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The power rule hasDerivAt_pow.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236183.main := by
  intro m x
  exact hasDerivAt_pow m x
