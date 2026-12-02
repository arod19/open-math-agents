import OMAStatements.S_mo_438471

-- Problem: mo-438471
-- Upstream: formal-conjectures statements/mo-438471.lean (declaration OMA.S_mo_438471.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a skew 2x2 matrix is t J with t = A01, and det = t^2; half-lines are connected.
-/

theorem OMA.solution : type_of% @OMA.S_mo_438471.main := by
  refine ⟨fun A hA => ?_, isConnected_Ioi, isConnected_Iio, ?_⟩
  · have h := fun i j => congrFun (congrFun hA i) j
    have e00 : A 0 0 = 0 := by have := h 0 0; simp at this; linarith
    have e11 : A 1 1 = 0 := by have := h 1 1; simp at this; linarith
    have e10 : A 1 0 = -A 0 1 := by have := h 0 1; simpa using this
    refine ⟨A 0 1, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_438471.J, e00, e11, e10]
    · rw [Matrix.det_fin_two, e00, e11, e10]; ring
  · ext t
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, Set.mem_setOf_eq, ne_iff_lt_or_gt]
    tauto
