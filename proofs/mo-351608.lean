import OMAStatements.S_mo_351608

-- Problem: mo-351608
-- Upstream: formal-conjectures statements/mo-351608.lean (declaration OMA.S_mo_351608.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compare one entry of each product: I vs -I, -1 vs 1, I vs -I.
-/

theorem OMA.solution : type_of% @OMA.S_mo_351608.main := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun (congrFun h 0) 0
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Y, Matrix.mul_apply, Fin.sum_univ_two] at this
    <;> norm_num [Complex.ext_iff] at this
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.X, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    <;> norm_num [Complex.ext_iff] at this
  · have := congrFun (congrFun h 0) 1
    simp [OMA.S_mo_351608.Y, OMA.S_mo_351608.Z, Matrix.mul_apply, Fin.sum_univ_two] at this
    <;> norm_num [Complex.ext_iff] at this
