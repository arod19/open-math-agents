import OMAStatements.S_mo_420110

-- Problem: mo-420110
-- Upstream: formal-conjectures statements/mo-420110.lean (declaration OMA.S_mo_420110.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Coefficients c i j x = F x i j; a matrix is the sum of its entries times the unit matrices.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420110.main := by
  intro Ω _ n F hF
  refine ⟨fun i j x => F x i j, hF, fun x => ?_⟩
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single (F x)
