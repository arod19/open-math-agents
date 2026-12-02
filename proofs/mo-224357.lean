import OMAStatements.S_mo_224357

-- Problem: mo-224357
-- Upstream: formal-conjectures statements/mo-224357.lean (declaration OMA.S_mo_224357.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. rearrangement inequality: two monotone sequences monovary (Monovary.sum_mul_comp_perm_le_sum_mul).
-/

theorem OMA.solution : type_of% @OMA.S_mo_224357.main := by
  intro n a b ha hb σ
  exact (ha.monovary hb).sum_mul_comp_perm_le_sum_mul
