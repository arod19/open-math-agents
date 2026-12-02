import OMAStatements.S_mo_324440

-- Problem: mo-324440
-- Upstream: formal-conjectures statements/mo-324440.lean (declaration OMA.S_mo_324440.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the integrand is 1 on [1, inf), which has infinite measure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_324440.main := by
  intro F hF
  have h : ∀ x ∈ Set.Ici (1 : ℝ), ENNReal.ofReal ((F x) ^ 2) = 1 := fun x hx => by
    rw [hF x hx]; simp
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ici h]
  simp
