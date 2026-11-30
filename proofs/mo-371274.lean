import OMAStatements.S_mo_371274

-- Problem: mo-371274
-- Upstream: formal-conjectures statements/mo-371274.lean (declaration OMA.S_mo_371274.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. P (X + W) = X + W since B is a left inverse of the Gram matrix.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B h
  have key : (X + W) * B * (X + W).transpose * (X + W) = X + W := by
    simp only [Matrix.mul_assoc]
    rw [h, Matrix.mul_one]
  rw [eq_sub_iff_add_eq, ← Matrix.mul_add]
  exact key
