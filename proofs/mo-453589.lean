import OMAStatements.S_mo_453589

-- Problem: mo-453589
-- Upstream: formal-conjectures statements/mo-453589.lean (declaration OMA.S_mo_453589.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. charpoly is invariant under conjugation and transpose.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453589.main := by
  intro n A B
  exact ⟨Matrix.charpoly_units_conj' A B, by rw [Matrix.charpoly_units_conj', Matrix.charpoly_transpose]⟩
