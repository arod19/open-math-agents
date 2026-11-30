import OMAStatements.S_mo_228056

-- Problem: mo-228056
-- Upstream: formal-conjectures statements/mo-228056.lean (declaration OMA.S_mo_228056.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = 0 gives c = 0 everywhere; x = 1 gives a + b + c = 0 everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228056.main := by
  intro I a b c
  constructor
  · rintro ⟨x, rfl | rfl, h⟩
    · left
      intro i
      simpa using h i
    · right
      intro i
      simpa using h i
  · rintro (h | h)
    · exact ⟨0, Or.inl rfl, fun i => by simp [h i]⟩
    · exact ⟨1, Or.inr rfl, fun i => by simpa using h i⟩
