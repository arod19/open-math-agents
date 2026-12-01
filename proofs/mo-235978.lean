import OMAStatements.S_mo_235978

-- Problem: mo-235978
-- Upstream: formal-conjectures statements/mo-235978.lean (declaration OMA.S_mo_235978.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235978.main := by
  decide +kernel
