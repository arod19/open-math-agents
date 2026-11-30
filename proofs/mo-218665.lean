import OMAStatements.S_mo_218665

-- Problem: mo-218665
-- Upstream: formal-conjectures statements/mo-218665.lean (declaration OMA.S_mo_218665.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compute the 3 x 3 matrix product entry and the row sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218665.main := by
  intro a b ha hb
  have h02 : (OMA.S_mo_218665.L a b * OMA.S_mo_218665.L a b) 0 2 = a * b := by
    simp [OMA.S_mo_218665.L, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨h02, by rw [h02]; positivity, fun i => ?_⟩
  fin_cases i <;> simp [OMA.S_mo_218665.L, Fin.sum_univ_three] <;> ring
