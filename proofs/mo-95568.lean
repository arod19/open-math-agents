import OMAStatements.S_mo_95568

-- Problem: mo-95568
-- Upstream: formal-conjectures statements/mo-95568.lean (declaration OMA.S_mo_95568.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. unfold mulVec; the indicator row picks out the sum over S i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_95568.main := by
  intro n x S
  funext i
  simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_mem]
