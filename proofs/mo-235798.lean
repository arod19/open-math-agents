import OMAStatements.S_mo_235798

-- Problem: mo-235798
-- Upstream: formal-conjectures statements/mo-235798.lean (declaration OMA.S_mo_235798.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 2 * kappa = kappa for infinite kappa (Cardinal.mul_eq_left); 1 != 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  have h2 : (2 : Cardinal) ≤ κ := by
    have := (Cardinal.nat_lt_aleph0 2).le.trans hκ
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [one_mul, mul_comm]
    exact (Cardinal.mul_eq_left hκ h2 two_ne_zero).symm
  · exact_mod_cast (by norm_num : (1 : ℕ) ≠ 2)
