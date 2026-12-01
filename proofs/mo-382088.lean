import OMAStatements.S_mo_382088

-- Problem: mo-382088
-- Upstream: formal-conjectures statements/mo-382088.lean (declaration OMA.S_mo_382088.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Numeric evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382088.main := by
  norm_num
