import OMAStatements.S_mo_401288

-- Problem: mo-401288
-- Upstream: formal-conjectures statements/mo-401288.lean (declaration OMA.S_mo_401288.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Entrywise 2x2 computation; trace zero gives the (2,2) entry.
-/

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, fun A hA => ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · rw [Matrix.trace_fin_two] at hA
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_401288.E, OMA.S_mo_401288.F, OMA.S_mo_401288.H] <;> linear_combination hA
