import OMAStatements.S_mo_337751

-- Problem: mo-337751
-- Upstream: formal-conjectures statements/mo-337751.lean (declaration OMA.S_mo_337751.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Direct 3 x 3 computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  intro m k
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_337751.e, Matrix.mul_apply, Fin.sum_univ_succ, add_comm]
  · simp [OMA.S_mo_337751.e, Matrix.det_fin_three]
