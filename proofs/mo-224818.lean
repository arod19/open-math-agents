import OMAStatements.S_mo_224818

-- Problem: mo-224818
-- Upstream: formal-conjectures statements/mo-224818.lean (declaration OMA.S_mo_224818.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sum over i of (S - a_i + mu) is n S - S + n mu; divide by n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224818.main := by
  intro n a μ hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
