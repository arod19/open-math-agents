import OMAStatements.S_mo_292113

-- Problem: mo-292113
-- Upstream: formal-conjectures statements/mo-292113.lean (declaration OMA.S_mo_292113.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. up to null sets the set is the interval [max 0 (x-r), min 1 (x+r)].
-/

theorem OMA.solution : type_of% @OMA.S_mo_292113.main := by
  intro x r hr
  have hae : (Set.Ioo (x - r) (x + r) ∩ Set.Icc 0 1 : Set ℝ) =ᵐ[MeasureTheory.volume]
      (Set.Icc (x - r) (x + r) ∩ Set.Icc 0 1 : Set ℝ) :=
    MeasureTheory.Ioo_ae_eq_Icc.inter (Filter.EventuallyEq.refl _ _)
  rw [MeasureTheory.measure_congr hae, Set.Icc_inter_Icc, Real.volume_Icc]
  congr 1
  rw [min_comm, max_comm]
