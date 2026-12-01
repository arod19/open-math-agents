import OMAStatements.S_mo_369793

-- Problem: mo-369793
-- Upstream: formal-conjectures statements/mo-369793.lean (declaration OMA.S_mo_369793.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compare the components of the pairs.
-/

theorem OMA.solution : type_of% @OMA.S_mo_369793.main := by
  intro X Y f g s
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
  simp only [OMA.S_mo_369793.step, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    subst h3; subst h4
    exact ⟨⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨⟨h3, h4⟩, h1, h2⟩
    subst h3; subst h4
    exact ⟨⟨h1, h2⟩, rfl, rfl⟩
