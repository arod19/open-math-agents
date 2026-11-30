import OMAStatements.S_mo_295205

-- Problem: mo-295205
-- Upstream: formal-conjectures statements/mo-295205.lean (declaration OMA.S_mo_295205.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. X = u v^T: rank <= 1, and A X B - C X D = (Au - Cu)... = 0 since Au = Cu and vB = vD.
-/

theorem OMA.solution : type_of% @OMA.S_mo_295205.main := by
  intro n A B C D u v hu hv hAC hBD
  refine ⟨Matrix.vecMulVec u v, ?_, Matrix.rank_vecMulVec_le u v, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have h1 := congrFun (congrFun h i) j
    simp [Matrix.vecMulVec_apply] at h1
    rcases h1 with h1 | h1 <;> simp_all
  · simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hAC, hBD, sub_self]
