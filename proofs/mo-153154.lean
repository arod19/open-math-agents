import OMAStatements.S_mo_153154

-- Problem: mo-153154
-- Upstream: formal-conjectures statements/mo-153154.lean (declaration OMA.S_mo_153154.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Write n = s^2: s^4/2 <= C s^3 gives s <= 2C.
-/

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ n = s ^ 2 :=
    ⟨Real.sqrt n, Real.sqrt_pos.mpr hn, (Real.sq_sqrt hn.le).symm⟩
  have hs : Real.sqrt ((s ^ 2) ^ 3) = s ^ 3 := by
    rw [show (s ^ 2) ^ 3 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hs] at h
  have h2 : s ≤ 2 * C := by
    by_contra hlt
    have h3 := mul_lt_mul_of_pos_left (not_le.mp hlt) (pow_pos hs0 3)
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 2 * C + s)]
