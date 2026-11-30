import OMAStatements.S_mo_363006

-- Problem: mo-363006
-- Upstream: formal-conjectures statements/mo-363006.lean (declaration OMA.S_mo_363006.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Product rule for the 2x2 determinant along a line.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363006.main := by
  refine ⟨fun x₁ x₂ y₁ y₂ v₁ v₂ w₁ w₂ => ?_, fun x₁ x₂ => by ring, ⟨1, 0, Or.inl one_ne_zero, by ring⟩⟩
  have hx1 := ((hasDerivAt_id' (0:ℝ)).mul_const v₁).const_add x₁
  have hx2 := ((hasDerivAt_id' (0:ℝ)).mul_const v₂).const_add x₂
  have hy1 := ((hasDerivAt_id' (0:ℝ)).mul_const w₁).const_add y₁
  have hy2 := ((hasDerivAt_id' (0:ℝ)).mul_const w₂).const_add y₂
  exact ((hx1.mul hy2).sub (hx2.mul hy1)).congr_deriv (by ring)
