import OMAStatements.S_mo_201438

-- Problem: mo-201438
-- Upstream: formal-conjectures statements/mo-201438.lean (declaration OMA.S_mo_201438.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (P - t)^2 = (1 - 2t) P + t^2 for an idempotent P; take traces.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t hP
  simp only [sub_mul, mul_sub, hP, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  ring
