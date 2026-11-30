import OMAStatements.S_arxiv_2610_42005

-- Problem: arxiv-2610.42005
-- Upstream: formal-conjectures statements/arxiv-2610.42005.lean (declaration OMA.S_arxiv_2610_42005.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the sum map from A times T is bijective iff injective with equal cards; injectivity is the difference condition.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_42005.main := by
  intro G _ _ _ A T _ _
  set f : {a // a ∈ A} × {t // t ∈ T} → G := fun p => p.1.val + p.2.val with hf
  have hcard : Fintype.card ({a // a ∈ A} × {t // t ∈ T}) = A.card * T.card := by
    simp [Fintype.card_prod, Fintype.card_coe]
  have hinj : Function.Injective f ↔
      (∀ a ∈ A, ∀ a' ∈ A, ∀ t ∈ T, ∀ t' ∈ T, a - a' = t - t' → a - a' = 0) := by
    constructor
    · intro h a ha a' ha' t ht t' ht' he
      have hfe : f (⟨a, ha⟩, ⟨t', ht'⟩) = f (⟨a', ha'⟩, ⟨t, ht⟩) := by
        show a + t' = a' + t
        calc a + t' = (a - a') + a' + t' := by abel
          _ = (t - t') + a' + t' := by rw [he]
          _ = a' + t := by abel
      have h1 := congrArg (fun p => p.1.val) (h hfe)
      simp only at h1
      rw [h1, sub_self]
    · rintro h ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ he
      change a + t = a' + t' at he
      have h1 : a - a' = t' - t := by
        calc a - a' = (a + t) - a' - t := by abel
          _ = (a' + t') - a' - t := by rw [he]
          _ = t' - t := by abel
      have haa : a = a' := sub_eq_zero.mp (h a ha a' ha' t' ht' t ht h1)
      subst haa
      have htt : t = t' := add_left_cancel he
      subst htt
      rfl
  rw [← hinj, ← hcard]
  constructor
  · intro h
    have hb : Function.Bijective f := (Function.bijective_iff_existsUnique f).mpr h
    exact ⟨Fintype.card_of_bijective hb, hb.1⟩
  · rintro ⟨hc, hi⟩
    exact (Function.bijective_iff_existsUnique f).mp
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩)
