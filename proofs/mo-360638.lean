import OMAStatements.S_mo_360638

-- Problem: mo-360638
-- Upstream: formal-conjectures statements/mo-360638.lean (declaration OMA.S_mo_360638.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |step a y| <= a|y|, so |orbit n| <= a^n |x| -> 0 (squeeze).
-/

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hstep : ∀ y, |OMA.S_mo_360638.step a y| ≤ a * |y| := by
    intro y
    unfold OMA.S_mo_360638.step
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_pos ha]
  have hb : ∀ n, |OMA.S_mo_360638.orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_360638.orbit]
    | succ n ih =>
      show |OMA.S_mo_360638.step a (OMA.S_mo_360638.orbit a x n)| ≤ _
      calc _ ≤ a * |OMA.S_mo_360638.orbit a x n| := hstep _
        _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha.le
        _ = a ^ (n + 1) * |x| := by ring
  refine ⟨hb, ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
  rw [zero_mul] at ht
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hb n) ht
