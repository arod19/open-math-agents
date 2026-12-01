import OMAStatements.S_mo_441379

-- Problem: mo-441379
-- Upstream: formal-conjectures statements/mo-441379.lean (declaration OMA.S_mo_441379.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  decide +kernel
