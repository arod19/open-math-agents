import OMAStatements.S_mo_347610

-- Problem: mo-347610
-- Upstream: formal-conjectures statements/mo-347610.lean (declaration OMA.S_mo_347610.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 2^(n - n/3) <= 2^(n-k) for k <= n/3, and the sum of C(n,k) 2^(n-k) over all k is 3^n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have hm : n / 3 ≤ n := Nat.div_le_self n 3
  have h3 : 3 ^ n = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * 2 ^ (n - k) := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, one_mul, mul_comm, Nat.cast_id]
  rw [h3, Finset.mul_sum]
  calc ∑ k ∈ Finset.range (n / 3 + 1), 2 ^ (n - n / 3) * Nat.choose n k
      ≤ ∑ k ∈ Finset.range (n / 3 + 1), Nat.choose n k * 2 ^ (n - k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ ∑ k ∈ Finset.range (n + 1), Nat.choose n k * 2 ^ (n - k) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
