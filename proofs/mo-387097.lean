import OMAStatements.S_mo_387097

-- Problem: mo-387097
-- Upstream: formal-conjectures statements/mo-387097.lean (declaration OMA.S_mo_387097.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trace(A^T A) is the sum of squared entries, 10 + 3/16, not 13.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387097.main := by
  intro A
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have h8 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
  simp [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]
  intro h
  nlinarith [h3, h2, h8]
