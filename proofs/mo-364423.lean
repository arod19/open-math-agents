import OMAStatements.S_mo_364423

-- Problem: mo-364423
-- Upstream: formal-conjectures statements/mo-364423.lean (declaration OMA.S_mo_364423.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (Ax).(Ay) = x.(A^T A y) = x.y.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
