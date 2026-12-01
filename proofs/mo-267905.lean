import OMAStatements.S_mo_267905

-- Problem: mo-267905
-- Upstream: formal-conjectures statements/mo-267905.lean (declaration OMA.S_mo_267905.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each difference is (x+y)-(z+w) with all four in A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267905.main := by
  intro A a b c d ha hb hc hd x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact Finset.mem_sub.mpr ⟨a + a, Finset.mem_add.mpr ⟨a, ha, a, ha, rfl⟩,
      a + a, Finset.mem_add.mpr ⟨a, ha, a, ha, rfl⟩, by ring⟩
  · exact Finset.mem_sub.mpr ⟨a + c, Finset.mem_add.mpr ⟨a, ha, c, hc, rfl⟩,
      b + c, Finset.mem_add.mpr ⟨b, hb, c, hc, rfl⟩, by ring⟩
  · exact Finset.mem_sub.mpr ⟨a + c, Finset.mem_add.mpr ⟨a, ha, c, hc, rfl⟩,
      a + d, Finset.mem_add.mpr ⟨a, ha, d, hd, rfl⟩, by ring⟩
  · exact Finset.mem_sub.mpr ⟨a + c, Finset.mem_add.mpr ⟨a, ha, c, hc, rfl⟩,
      b + d, Finset.mem_add.mpr ⟨b, hb, d, hd, rfl⟩, by ring⟩
