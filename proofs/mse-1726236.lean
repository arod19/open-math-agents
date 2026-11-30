import OMAStatements.S_mse_1726236

-- Problem: mse-1726236
-- Upstream: formal-conjectures statements/mse-1726236.lean (declaration OMA.S_mse_1726236.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. product (m+1) = product m times the (m+1) factor; (1-1/p)^-1 = p/(p-1).
-/

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have hsucc : ∀ m : ℕ, OMA.S_mse_1726236.product (m + 1) = OMA.S_mse_1726236.product m *
      (if (m + 1).Prime then (1 - 1 / ((m + 1 : ℕ) : ℚ))⁻¹ else 1) := by
    intro m
    unfold OMA.S_mse_1726236.product
    rw [Finset.prod_range_succ]
  refine ⟨fun n => ?_, fun p hp => ?_, fun n hn hnp => ?_⟩
  · unfold OMA.S_mse_1726236.product
    apply Finset.prod_pos
    intro p _
    split_ifs with h
    · have h2 : (2 : ℚ) ≤ p := by exact_mod_cast h.two_le
      apply inv_pos.mpr
      rw [sub_pos, div_lt_one (by linarith)]
      linarith
    · norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    have hm : (1 : ℚ) ≤ m := by
      have := hp.two_le
      exact_mod_cast (by omega : 1 ≤ m)
    have hm0 : (m : ℚ) ≠ 0 := by linarith
    simp only [Nat.add_sub_cancel]
    rw [hsucc, if_pos hp]
    push_cast
    have h1 : (m : ℚ) + 1 ≠ 0 := by linarith
    field_simp
    linear_combination (OMA.S_mse_1726236.product m) * (mul_inv_cancel₀ hm0)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hsucc, if_neg hnp, mul_one]
