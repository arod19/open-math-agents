import OMAStatements.S_mo_412556

-- Problem: mo-412556
-- Upstream: formal-conjectures statements/mo-412556.lean (declaration OMA.S_mo_412556.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. swap the double sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412556.main := by
  intro n A x y
  have : ∑ i, ∑ j, y i * A j i * x j = ∑ i, ∑ j, x i * A i j * y j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring
