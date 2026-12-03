import OMAStatements.S_mo_38982

-- Problem: mo-38982
-- Upstream: formal-conjectures statements/mo-38982.lean (declaration OMA.S_mo_38982.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x in (a, c) outside (a, b) and (b, c) must be b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_38982.main := by
  intro a b c hab hbc
  ext x
  simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h3 (Or.inl ⟨h1, hlt⟩)
    · exact h3 (Or.inr ⟨hgt, h2⟩)
  · rintro rfl
    refine ⟨⟨hab, hbc⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact lt_irrefl _ h
