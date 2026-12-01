import OMAStatements.S_mo_438833

-- Problem: mo-438833
-- Upstream: formal-conjectures statements/mo-438833.lean (declaration OMA.S_mo_438833.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Induction on k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438833.main := by
  intro N k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
