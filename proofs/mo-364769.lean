import OMAStatements.S_mo_364769

-- Problem: mo-364769
-- Upstream: formal-conjectures statements/mo-364769.lean (declaration OMA.S_mo_364769.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. entrywise 2x2 computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364769.main := by
  intro B P Q
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [B, P, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00
