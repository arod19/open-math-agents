import OMAStatements.S_mo_50671

-- Problem: mo-50671
-- Upstream: formal-conjectures statements/mo-50671.lean (declaration OMA.S_mo_50671.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trivial numeric facts and the integrals of x and 1 on [0,1].
-/

theorem OMA.solution : type_of% @OMA.S_mo_50671.main := by
  refine ⟨by norm_num, by norm_num, hasDerivAt_const _ _, fun n => ?_, by norm_num⟩
  norm_num [integral_id]
