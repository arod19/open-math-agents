import OMAStatements.S_mo_368287

-- Problem: mo-368287
-- Upstream: formal-conjectures statements/mo-368287.lean (declaration OMA.S_mo_368287.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a finset minimizing the cost among those whose span contains u (univ works), by Finset.exists_min_image.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  intro n N v u c hu
  classical
  have hne : (Finset.univ.filter
      (fun t : Finset (Fin N) => u ∈ Submodule.span ℝ (v '' (t : Set (Fin N))))).Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_univ, Set.image_univ]
    exact hu
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ (fun t => ∑ i ∈ t, c i) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs hmin
  exact ⟨s, hs, fun t ht => hmin t ht⟩
