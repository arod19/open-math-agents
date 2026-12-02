import OMAStatements.S_mo_270722

-- Problem: mo-270722
-- Upstream: formal-conjectures statements/mo-270722.lean (declaration OMA.S_mo_270722.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the pushforward gives the finite set range g mass 1, but the Gaussian has no atoms.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_270722.main := by
  intro μ _ g h
  have hm : Measurable g := measurable_of_countable g
  have h1 : Measure.map g μ (Set.range g) = 1 := by
    rw [Measure.map_apply hm (Set.finite_range g).measurableSet, Set.preimage_range, measure_univ]
  haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h0 : gaussianReal 0 1 (Set.range g) = 0 := (Set.finite_range g).measure_zero _
  rw [h, h0] at h1
  exact zero_ne_one h1
