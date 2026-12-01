import OMAStatements.S_mo_452139

-- Problem: mo-452139
-- Upstream: formal-conjectures statements/mo-452139.lean (declaration OMA.S_mo_452139.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_452139.main := by
  decide +kernel
