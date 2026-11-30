import OMAStatements.S_mo_255857

-- Problem: mo-255857
-- Upstream: formal-conjectures statements/mo-255857.lean (declaration OMA.S_mo_255857.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (1 - q) times the geometric sum is 1 - q^N; conjugate by a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255857.main := by
  intro R _ a q N
  have hg : (1 - q) * ∑ k ∈ Finset.range N, q ^ k = 1 - q ^ N := mul_neg_geom_sum q N
  calc (a : R) * (1 - q) * ((∑ k ∈ Finset.range N, q ^ k) * ↑a⁻¹)
      = (a : R) * ((1 - q) * ∑ k ∈ Finset.range N, q ^ k) * ↑a⁻¹ := by simp only [mul_assoc]
    _ = (a : R) * (1 - q ^ N) * ↑a⁻¹ := by rw [hg]
    _ = 1 - (a : R) * q ^ N * ↑a⁻¹ := by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
