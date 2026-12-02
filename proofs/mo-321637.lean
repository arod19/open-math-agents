import OMAStatements.S_mo_321637

-- Problem: mo-321637
-- Upstream: formal-conjectures statements/mo-321637.lean (declaration OMA.S_mo_321637.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. any selection sums to at most the positive parts; select exactly the positive p_i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_321637.main := by
  intro n p t
  constructor
  · rintro ⟨π, h⟩
    refine h.trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact le_max_right _ _
    · exact le_max_left _ _
  · intro h
    refine ⟨fun i => decide (0 < p i), h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))⟩
    by_cases hp : 0 < p i
    · simp [hp, max_eq_right hp.le]
    · simp [hp, max_eq_left (not_lt.mp hp)]
