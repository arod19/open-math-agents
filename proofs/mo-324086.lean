import OMAStatements.S_mo_324086

-- Problem: mo-324086
-- Upstream: formal-conjectures statements/mo-324086.lean (declaration OMA.S_mo_324086.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Strassen's identities, by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324086.main := by
  intro R _ a b c d e f g h
  dsimp only
  exact ⟨by ring, by ring, by ring, by ring⟩
