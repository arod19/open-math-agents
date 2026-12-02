import OMAStatements.S_mo_234749

-- Problem: mo-234749
-- Upstream: formal-conjectures statements/mo-234749.lean (declaration OMA.S_mo_234749.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the commutator of the two segments equals (1-t)t (AD + CB - BC - DA); evaluate at t = 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  have key : ∀ t : ℝ, ((1 - t) • A + t • C) * ((1 - t) • B + t • D) -
      ((1 - t) • B + t • D) * ((1 - t) • A + t • C) =
      ((1 - t) * t) • (A * D + C * B - (B * C + D * A)) := by
    intro t
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add]
    rw [hAB, hCD]
    module
  constructor
  · intro h
    have := key (1 / 2)
    rw [h (1 / 2), sub_self] at this
    have h2 := this.symm
    rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · exact sub_eq_zero.mp h2
  · intro h t
    have := key t
    rw [h, sub_self, smul_zero] at this
    exact sub_eq_zero.mp this
