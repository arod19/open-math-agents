import OMAStatements.S_mo_269421

-- Problem: mo-269421
-- Upstream: formal-conjectures statements/mo-269421.lean (declaration OMA.S_mo_269421.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. diagonal matrices with entries +-1; compute entrywise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269421.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal]
  · simp [Matrix.det_diagonal, Fin.prod_univ_two]
  · simp [Matrix.det_diagonal, Fin.prod_univ_three]
  · simp [Matrix.det_diagonal, Fin.prod_univ_two, Fin.prod_univ_three]
