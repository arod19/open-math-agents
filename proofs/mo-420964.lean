import OMAStatements.S_mo_420964

-- Problem: mo-420964
-- Upstream: formal-conjectures statements/mo-420964.lean (declaration OMA.S_mo_420964.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Entrywise 2x2 computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420964.main := by
  intro c₁ c₂ J
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [c₁, c₂, J, Matrix.mul_apply, Fin.sum_univ_two])
    | (intro h; have := congrFun (congrFun h 0) 1; simp [c₂] at this)
