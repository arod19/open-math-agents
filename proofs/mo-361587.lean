import OMAStatements.S_mo_361587

-- Problem: mo-361587
-- Upstream: formal-conjectures statements/mo-361587.lean (declaration OMA.S_mo_361587.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u = sqrt(|x-y|^delta), v = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_361587.main := by
  intro x y δ _ _
  refine ⟨Real.sqrt (|x - y| ^ δ), 0, ?_, ?_⟩
  · rw [sub_zero, Real.sq_sqrt (Real.rpow_nonneg (abs_nonneg _) _)]
  · intro hxy
    rw [ne_eq, Real.sqrt_eq_zero (Real.rpow_nonneg (abs_nonneg _) _)]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _).ne'
