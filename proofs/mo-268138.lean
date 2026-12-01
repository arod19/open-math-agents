import OMAStatements.S_mo_268138

-- Problem: mo-268138
-- Upstream: formal-conjectures statements/mo-268138.lean (declaration OMA.S_mo_268138.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Induction with (n+1) C(2n+2, n+1) = 2 (2n+1) C(2n, n).
-/

theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hs
  have key : ∀ n, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rw [hs, ih]
      have h := Nat.succ_mul_centralBinom_succ n
      have hq : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) = 2 * (2 * (n : ℚ) + 1) * Nat.centralBinom n := by
        exact_mod_cast h
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [div_mul_eq_mul_div, div_eq_iff hn]
      linear_combination -hq
  exact ⟨key, fun n => ⟨Nat.centralBinom n, by rw [key n]; norm_cast⟩⟩
