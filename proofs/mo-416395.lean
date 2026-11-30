import OMAStatements.S_mo_416395

-- Problem: mo-416395
-- Upstream: formal-conjectures statements/mo-416395.lean (declaration OMA.S_mo_416395.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 1 / lambda_k^4 <= 1 / (k + 1)^2, a summable series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416395.main := by
  intro lam h
  have hs : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hs
  · have := (h k).1
    positivity
  · obtain ⟨hp, hk⟩ := h k
    have h1 : ((k : ℝ) + 1) ^ 2 ≤ lam k ^ 4 := by
      have : 0 ≤ (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1) ^ 2 ≤ (lam k ^ 2) ^ 2 := pow_le_pow_left₀ this hk 2
        _ = lam k ^ 4 := by ring
    exact one_div_le_one_div_of_le (by positivity) h1
