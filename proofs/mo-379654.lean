import OMAStatements.S_mo_379654

-- Problem: mo-379654
-- Upstream: formal-conjectures statements/mo-379654.lean (declaration OMA.S_mo_379654.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Card bounds from the subset relations (card_le_card and card_union_le), then omega.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379654.main := by
  intro V E _ _ v v₁ v₂ v₃ e e₁ e₂ e₃ h1 h2 h3 he k1 k2 k3
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  have c3 := Finset.card_le_card h3
  have ce := (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact ⟨by omega, by omega, fun h => by omega⟩
