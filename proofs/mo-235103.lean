import OMAStatements.S_mo_235103

-- Problem: mo-235103
-- Upstream: formal-conjectures statements/mo-235103.lean (declaration OMA.S_mo_235103.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if some f t <= 0, the intermediate value theorem on [a, t] gives a zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235103.main := by
  intro f a b hab hf ha
  constructor
  · intro h t ht
    by_contra hneg
    rw [not_lt] at hneg
    have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' ht.1 (hf.mono hsub) ⟨hneg, ha.le⟩
    exact h c (hsub hc) hc0
  · intro h t ht
    exact (h t ht).ne'
