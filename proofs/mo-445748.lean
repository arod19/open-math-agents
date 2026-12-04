import OMAStatements.S_mo_445748

-- Problem: mo-445748
-- Upstream: formal-conjectures statements/mo-445748.lean (declaration OMA.S_mo_445748.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 4y = 2x = 0 and 2y = x != 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨hdiv ▸ hne, ?_, ?_⟩
  · rw [← hdiv, add_assoc, ← hdiv, ht]
  · rintro rfl
    exact hne (by rw [hdiv, add_zero])
