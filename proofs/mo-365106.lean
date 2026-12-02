import OMAStatements.S_mo_365106

-- Problem: mo-365106
-- Upstream: formal-conjectures statements/mo-365106.lean (declaration OMA.S_mo_365106.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct matrix computation entry by entry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365106.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have := congrFun (congrFun h 3) 0
    simp [sq, Matrix.mul_apply, Fin.sum_univ_four] at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
