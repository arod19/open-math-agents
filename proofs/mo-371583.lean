import OMAStatements.S_mo_371583

-- Problem: mo-371583
-- Upstream: formal-conjectures statements/mo-371583.lean (declaration OMA.S_mo_371583.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. C^T = C since B is symmetric, so (CA)^T B = A C B = A = B C A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371583.main := by
  intro n A B C hA hB hBC hCB
  have hCt : C.transpose = C := by
    have h1 : C.transpose * B = 1 := by
      rw [← hB, ← Matrix.transpose_mul, hBC, Matrix.transpose_one]
    calc C.transpose = C.transpose * (B * C) := by rw [hBC, Matrix.mul_one]
      _ = C := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.transpose_mul, hA, hCt, Matrix.mul_assoc, hCB, Matrix.mul_one, ← Matrix.mul_assoc, hBC,
    Matrix.one_mul]
