import OMAStatements.S_oeis_a286430

-- Agent: codex
-- Model: gpt-6.2
-- Problem: oeis-a286430
-- Upstream: formal-conjectures statements/oeis-a286430.lean (declaration OMA.S_oeis_a286430.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Disproof: the n=4 recurrence contradicts the coefficient of X^4 in the generating-function identity (0 versus 36).
-/

open OMA.S_oeis_a286430 PowerSeries

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286430.main) := by
  rintro ⟨hf, hr, hg⟩
  have h4 := hr 4 (by omega)
  have hc := congrArg (PowerSeries.coeff 4) hg
  norm_num [series, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, pow_succ, PowerSeries.coeff_X] at hc h4
  have hn2 : PowerSeries.constantCoeff (2 : ℤ⟦X⟧) = 2 := by rfl
  have hn18 : PowerSeries.constantCoeff (18 : ℤ⟦X⟧) = 18 := by rfl
  rw [hn2, hn18] at hc
  omega
