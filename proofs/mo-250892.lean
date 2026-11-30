import OMAStatements.S_mo_250892

-- Problem: mo-250892
-- Upstream: formal-conjectures statements/mo-250892.lean (declaration OMA.S_mo_250892.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. entrywise computation of the explicit 4 by 4 matrices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250892.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_250892.Q, OMA.S_mo_250892.A, Matrix.mul_apply, Fin.sum_univ_four]
  · simp [OMA.S_mo_250892.Q, Matrix.trace, Fin.sum_univ_four]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_250892.A, OMA.S_mo_250892.D] <;> norm_num
