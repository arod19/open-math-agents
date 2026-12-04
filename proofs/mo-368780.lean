import OMAStatements.S_mo_368780

-- Problem: mo-368780
-- Upstream: formal-conjectures statements/mo-368780.lean (declaration OMA.S_mo_368780.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Numeric evaluation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368780.main := by
  norm_num
