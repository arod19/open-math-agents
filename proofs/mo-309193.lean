import OMAStatements.S_mo_309193

-- Problem: mo-309193
-- Upstream: formal-conjectures statements/mo-309193.lean (declaration OMA.S_mo_309193.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (1 - q_j) prod_{i != j} q_i = prod_{i != j} q_i - prod q; |[2,m]| = m - 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309193.main := by
  intro m z t q
  have key : ∀ j ∈ Finset.Icc 2 m, (1 - q j) * ∏ i ∈ (Finset.Icc 1 m).erase j, q i =
      ∏ i ∈ (Finset.Icc 1 m).erase j, q i - ∏ i ∈ Finset.Icc 1 m, q i := by
    intro j hj
    have hj' : j ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc] at hj ⊢; omega
    rw [sub_mul, one_mul, Finset.mul_prod_erase _ _ hj']
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show m + 1 - 2 = m - 1 by omega]
