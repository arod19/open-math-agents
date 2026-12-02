import OMAStatements.S_mo_151489

-- Problem: mo-151489
-- Upstream: formal-conjectures statements/mo-151489.lean (declaration OMA.S_mo_151489.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. compare with the geometric series sum of x^n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_151489.main := by
  intro x hx hx1
  have hle : ∀ n : ℕ, (if Nat.Prime n then x ^ n else 0) ≤ x ^ n := fun n => by
    split_ifs
    exacts [le_rfl, pow_nonneg hx n]
  have hnn : ∀ n : ℕ, 0 ≤ (if Nat.Prime n then x ^ n else 0) := fun n => by
    split_ifs
    exacts [pow_nonneg hx n, le_rfl]
  have hs := summable_geometric_of_lt_one hx hx1
  have hs2 := Summable.of_nonneg_of_le hnn hle hs
  refine ⟨hs2, ?_⟩
  calc _ ≤ ∑' n : ℕ, x ^ n := hs2.tsum_le_tsum hle hs
    _ = (1 - x)⁻¹ := tsum_geometric_of_lt_one hx hx1
