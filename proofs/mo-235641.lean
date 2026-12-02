import OMAStatements.S_mo_235641

-- Problem: mo-235641
-- Upstream: formal-conjectures statements/mo-235641.lean (declaration OMA.S_mo_235641.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. swap sums: both sides equal sum_j (sum_i p_i A_ij) B_jk.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  have e : ∀ (P : I → ℝ) (M : I → J → ℝ),
      (∑ i, ∑ j, P i * M i j * B j k) = ∑ j, (∑ i, P i * M i j) * B j k := by
    intro P M
    rw [Finset.sum_comm]
    simp [Finset.sum_mul]
  rw [e, e]
  simp_rw [h]
