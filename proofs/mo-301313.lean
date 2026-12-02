import OMAStatements.S_mo_301313

-- Problem: mo-301313
-- Upstream: formal-conjectures statements/mo-301313.lean (declaration OMA.S_mo_301313.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. an injective row map from Fin k into Fin 1 forces k <= 1; a 1x1 minor is an entry in {0, 1, -1}.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301313.main := by
  intro n A hA k f g hf _
  have hk : k ≤ 1 := by simpa using Fintype.card_le_of_injective f hf
  interval_cases k
  · exact ⟨1, by simp⟩
  · rw [Matrix.det_unique]
    have h0 : f default = 0 := Subsingleton.elim _ _
    simp only [Matrix.submatrix_apply, h0]
    rcases hA (g 0) with h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
