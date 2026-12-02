import OMAStatements.S_mo_423769

-- Problem: mo-423769
-- Upstream: formal-conjectures statements/mo-423769.lean (declaration OMA.S_mo_423769.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. swap the double sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423769.main := by
  intro n b c
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring
