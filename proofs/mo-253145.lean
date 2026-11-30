import OMAStatements.S_mo_253145

-- Problem: mo-253145
-- Upstream: formal-conjectures statements/mo-253145.lean (declaration OMA.S_mo_253145.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the kernel enumerates all 512 relations by decide.
-/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem OMA.solution : type_of% @OMA.S_mo_253145.main := by
  decide
