import OMAStatements.S_mo_444926

-- Problem: mo-444926
-- Upstream: formal-conjectures statements/mo-444926.lean (declaration OMA.S_mo_444926.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. If n^2 differed from q^2, alpha would be rational.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444926.main := by
  intro alpha ha m n p q h
  have hnq : (n : ℝ) ^ 2 = (q : ℝ) ^ 2 := by
    by_contra hne
    have hd : (q : ℝ) ^ 2 - (n : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have e : alpha = ((m : ℝ) ^ 2 - (p : ℝ) ^ 2) / ((q : ℝ) ^ 2 - (n : ℝ) ^ 2) := by
      rw [eq_div_iff hd]
      linear_combination -h
    apply ha
    rw [e]
    exact ⟨((m : ℚ) ^ 2 - (p : ℚ) ^ 2) / ((q : ℚ) ^ 2 - (n : ℚ) ^ 2), by push_cast; rfl⟩
  have hnq' : n = q := by
    have : n ^ 2 = q ^ 2 := by exact_mod_cast hnq
    exact Nat.pow_left_injective (by norm_num) this
  subst hnq'
  have hmp : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by linarith
  have : m ^ 2 = p ^ 2 := by exact_mod_cast hmp
  exact ⟨Nat.pow_left_injective (by norm_num) this, rfl⟩
