import OMAStatements.S_mo_349758

-- Problem: mo-349758
-- Upstream: formal-conjectures statements/mo-349758.lean (declaration OMA.S_mo_349758.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Fintype.card_le_of_injective; conversely Fin.castLE.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349758.main := by
  intro n k
  constructor
  · rintro ⟨c, hc⟩
    simpa using Fintype.card_le_of_injective c hc
  · intro h
    exact ⟨Fin.castLE h, Fin.castLE_injective h⟩
