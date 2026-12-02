import OMAStatements.S_mo_413396

-- Problem: mo-413396
-- Upstream: formal-conjectures statements/mo-413396.lean (declaration OMA.S_mo_413396.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct numeric check (norm_num).
-/

theorem OMA.solution : type_of% @OMA.S_mo_413396.main := by
  norm_num
