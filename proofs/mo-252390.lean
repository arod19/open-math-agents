import OMAStatements.S_mo_252390

-- Problem: mo-252390
-- Upstream: formal-conjectures statements/mo-252390.lean (declaration OMA.S_mo_252390.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252390.main := by
  decide +kernel
