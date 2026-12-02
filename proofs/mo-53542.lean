import OMAStatements.S_mo_53542

-- Problem: mo-53542
-- Upstream: formal-conjectures statements/mo-53542.lean (declaration OMA.S_mo_53542.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each term lies in [-1/2, 1/2] and there are at most n^2 terms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  intro n A hA I J
  have hterm : ∀ i j, |A i j - 1 / 2| ≤ 1 / 2 := fun i j => by
    rw [abs_le]; constructor <;> linarith [(hA i j).1, (hA i j).2]
  have hI : (I.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ I)
  have hJ : (J.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ J)
  calc |∑ i ∈ I, ∑ j ∈ J, (A i j - 1 / 2)| ≤ ∑ i ∈ I, ∑ j ∈ J, |A i j - 1 / 2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = (I.card * J.card : ℝ) / 2 := by simp [Finset.sum_const]; ring
    _ ≤ (n : ℝ) ^ 2 / 2 := by
        have : (I.card * J.card : ℝ) ≤ n * n := mul_le_mul hI hJ (by positivity) (by positivity)
        nlinarith
