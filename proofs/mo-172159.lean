import OMAStatements.S_mo_172159

-- Problem: mo-172159
-- Upstream: formal-conjectures statements/mo-172159.lean (declaration OMA.S_mo_172159.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. E is not all of Fin n, so some i outside E has b i = a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172159.main := by
  intro n E a b hE hb
  have : ∃ i, i ∉ E := by
    by_contra h
    push_neg at h
    have hu : E = Finset.univ := Finset.eq_univ_of_forall h
    rw [hu, Finset.card_univ, Fintype.card_fin] at hE
    exact lt_irrefl _ hE
  obtain ⟨i, hi⟩ := this
  exact ⟨i, hi, hb i hi⟩
