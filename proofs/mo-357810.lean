import OMAStatements.S_mo_357810

-- Problem: mo-357810
-- Upstream: formal-conjectures statements/mo-357810.lean (declaration OMA.S_mo_357810.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. monotone N; Poisson mass at 0 is e^(-t).
-/

theorem OMA.solution : type_of% @OMA.S_mo_357810.main := by
  refine ⟨fun N hN t => ⟨fun ⟨s, hts, hs⟩ => ?_, fun h => ⟨t, le_rfl, h⟩⟩, fun t => ?_⟩
  · have := hN hts
    rw [hs] at this
    omega
  · rw [ProbabilityTheory.poissonMeasure_real_singleton]
    simp
