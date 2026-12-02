import OMAStatements.S_mo_239351

-- Problem: mo-239351
-- Upstream: formal-conjectures statements/mo-239351.lean (declaration OMA.S_mo_239351.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. q^((n+1)^2) <= q^(n+1); compare with the geometric series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239351.main := by
  intro q hq0 hq1
  have hle : ∀ n : ℕ, q ^ ((n + 1) ^ 2) ≤ q ^ (n + 1) := fun n =>
    pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)
  have hs : Summable (fun n : ℕ => q ^ (n + 1)) :=
    (summable_geometric_of_lt_one hq0 hq1).comp_injective (add_left_injective 1)
  have hs2 : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) hle hs
  refine ⟨hs2, ?_⟩
  calc (∑' n : ℕ, q ^ ((n + 1) ^ 2)) ≤ ∑' n : ℕ, q ^ (n + 1) := hs2.tsum_le_tsum hle hs
    _ = q / (1 - q) := by
      simp_rw [pow_succ']
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
