import OMAStatements.S_mo_219194

-- Problem: mo-219194
-- Upstream: formal-conjectures statements/mo-219194.lean (declaration OMA.S_mo_219194.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A finite computation, decided by the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by
  decide +kernel
