import OMAStatements.S_mo_455676

-- Problem: mo-455676
-- Upstream: formal-conjectures statements/mo-455676.lean (declaration OMA.S_mo_455676.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The two filters split Fin m (card_filter_add_card_filter_not), so the counts add to m < m + n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have key : (Finset.univ.filter (fun i => child i = true)).card +
      (Finset.univ.filter (fun i => child i = false)).card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (fun i => child i = true)
    simpa using h
  exact ⟨key, fun hn => by omega⟩
