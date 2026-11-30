import OMAStatements.S_mo_208230

-- Problem: mo-208230
-- Upstream: formal-conjectures statements/mo-208230.lean (declaration OMA.S_mo_208230.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. s and its preimage are disjoint with equal measure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_208230.main := by
  intro α _ μ f s hm hd he
  calc μ s + μ s = μ s + μ (f ⁻¹' s) := by rw [he]
    _ = μ (s ∪ f ⁻¹' s) := (MeasureTheory.measure_union hd hm).symm
    _ ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ _)
