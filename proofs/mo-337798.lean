import OMAStatements.S_mo_337798

-- Problem: mo-337798
-- Upstream: formal-conjectures statements/mo-337798.lean (declaration OMA.S_mo_337798.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Direct 3 x 3 computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337798.main := by
  intro R _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_337798.shift, Matrix.mul_apply, Fin.sum_univ_succ]
