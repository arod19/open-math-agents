import OMAStatements.S_mo_428191

-- Problem: mo-428191
-- Upstream: formal-conjectures statements/mo-428191.lean (declaration OMA.S_mo_428191.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the mean is 0 and ||x|| = 1 a.e., so the complement is null; id is 1-Lipschitz.
-/

theorem OMA.solution : type_of% @OMA.S_mo_428191.main := by
  intro E _ _ _ μ _ hnorm hmean
  refine ⟨LipschitzWith.id, ?_⟩
  rw [hmean]
  simp only [sub_zero]
  have hnull : μ {x : E | (1 / 2 : ℝ) < ‖x‖}ᶜ = 0 := by
    rw [MeasureTheory.ae_iff] at hnorm
    refine MeasureTheory.measure_mono_null (fun x hx => ?_) hnorm
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hx ⊢
    intro h
    rw [h] at hx
    norm_num at hx
  rw [MeasureTheory.measure_congr (MeasureTheory.ae_eq_univ.mpr hnull), MeasureTheory.measure_univ]
