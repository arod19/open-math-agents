import OMAStatements.S_mo_230335

-- Problem: mo-230335
-- Upstream: formal-conjectures statements/mo-230335.lean (declaration OMA.S_mo_230335.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. coeff of PQ is a sum of m+1 products, each bounded by A B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230335.main := by
  intro P Q A B m hA hB hP hQ
  rw [Polynomial.coeff_mul]
  calc |∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, P.coeff x.1 * Q.coeff x.2|
      ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, |P.coeff x.1 * Q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, A * B := Finset.sum_le_sum fun x _ => by
        rw [abs_mul]; exact mul_le_mul (hP _) (hQ _) (abs_nonneg _) hA
    _ = ((m + 1 : ℕ) : ℤ) * A * B := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_assoc]
