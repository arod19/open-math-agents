import OMAStatements.S_mo_424366

-- Problem: mo-424366
-- Upstream: formal-conjectures statements/mo-424366.lean (declaration OMA.S_mo_424366.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if not K4, pick a nonedge {a,b} and any third vertex c in Fin 4
-/

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push Not at h
    rcases h with ⟨a, b, hab, hnab⟩
    have hcard : 0 < ((Finset.univ.erase a).erase b).card := by
      have h1 : (Finset.univ.erase a : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      have h2 : ((Finset.univ.erase a).erase b).card = 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), h1]
      omega
    rcases Finset.card_pos.mp hcard with ⟨c, hc⟩
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    exact ⟨a, b, c, hab, hc.2.1.symm, hc.1.symm, fun ⟨h1, _, _⟩ => hnab h1⟩
