import OMAStatements.S_mo_180297

-- Problem: mo-180297
-- Upstream: formal-conjectures statements/mo-180297.lean (declaration OMA.S_mo_180297.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180297.main := by
  decide +kernel
