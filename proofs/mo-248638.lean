import OMAStatements.S_mo_248638

-- Problem: mo-248638
-- Upstream: formal-conjectures statements/mo-248638.lean (declaration OMA.S_mo_248638.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Unique lifts give injective and surjective fiber maps; conversely surjectivity gives a lift and injectivity its uniqueness.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro H m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ h
      have hd : d t1 = d t2 := congrArg Subtype.val h
      have hu : q (d t1) = f m := by rw [comm, h1]
      obtain ⟨t, _, ht⟩ := H m (d t1) hu
      have e1 := ht t1 ⟨h1, rfl⟩
      have e2 := ht t2 ⟨h2, hd.symm⟩
      exact Subtype.ext (e1.trans e2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := H m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro H m u hu
    obtain ⟨⟨t, ht⟩, he⟩ := (H m).2 ⟨u, hu⟩
    have hdt : d t = u := congrArg Subtype.val he
    refine ⟨t, ⟨ht, hdt⟩, fun t' ht' => ?_⟩
    have key : OMA.S_mo_248638.fiberMap f p q d comm m ⟨t', ht'.1⟩ =
        OMA.S_mo_248638.fiberMap f p q d comm m ⟨t, ht⟩ := Subtype.ext (ht'.2.trans hdt.symm)
    exact congrArg Subtype.val ((H m).1 key)
