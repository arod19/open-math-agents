import OMAStatements.S_mo_412023

-- Problem: mo-412023
-- Upstream: formal-conjectures statements/mo-412023.lean (declaration OMA.S_mo_412023.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. commutators vanish in a commutative group, so derivedSeries (j+1) is trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hbot : ⁅derivedSeries G j, derivedSeries G j⁆ = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm g₁ g₂, mul_inv_cancel_right, mul_inv_cancel]
  rw [derivedSeries_succ, hbot, Subgroup.mem_bot]
