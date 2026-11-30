import OMAStatements.S_mo_313322

-- Problem: mo-313322
-- Upstream: formal-conjectures statements/mo-313322.lean (declaration OMA.S_mo_313322.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. range f = f(closure D) lies in the closure of f(D).
-/

theorem OMA.solution : type_of% @OMA.S_mo_313322.main := by
  intro X Y _ _ f hf D hD
  apply le_antisymm (closure_mono (Set.image_subset_range f D))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨x, rfl⟩
  apply image_closure_subset_closure_image hf
  exact ⟨x, by rw [hD.closure_eq]; trivial, rfl⟩
