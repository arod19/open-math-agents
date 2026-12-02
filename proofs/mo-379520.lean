import OMAStatements.S_mo_379520

-- Problem: mo-379520
-- Upstream: formal-conjectures statements/mo-379520.lean (declaration OMA.S_mo_379520.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a 4-cycle a-b-c-d is the same as two common neighbours b != d of a and c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, h1, h2, h3, h4⟩
    refine ⟨a, c, hac, Finset.one_lt_card.mpr ⟨b, ?_, d, ?_, hbd⟩⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · exact ⟨h1, h2.symm⟩
    · exact ⟨h4.symm, h3⟩
  · rintro ⟨a, c, hac, hcard⟩
    obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    exact ⟨a, b, c, d, G.ne_of_adj hb.1, hac, G.ne_of_adj hd.1, (G.ne_of_adj hb.2).symm, hbd,
      G.ne_of_adj hd.2, hb.1, hb.2.symm, hd.2, hd.1.symm⟩
