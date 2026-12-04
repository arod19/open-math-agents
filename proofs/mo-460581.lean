import OMAStatements.S_mo_460581

-- Problem: mo-460581
-- Upstream: formal-conjectures statements/mo-460581.lean (declaration OMA.S_mo_460581.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Prove the projection matrix is symmetric and idempotent, and rewrite its quadratic form as a square.
-/

-- Agent: codex
-- Model: gpt-6.2

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_460581.main := by
  intro a b h
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![a^2, a*b; a*b, b^2]
  change P.transpose = P ∧ P * P * P - P = 0 ∧
    ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j
  have hP : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a ^ 2 * h
    · linear_combination (a*b) * h
    · linear_combination (a*b) * h
    · linear_combination b ^ 2 * h
  refine ⟨?_, by simp [hP], ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  · intro v
    have hquad : (∑ i, ∑ j, v i * P i j * v j) = (a * v 0 + b * v 1) ^ 2 := by
      simp [P, Fin.sum_univ_two]
      ring
    rw [hquad]
    exact sq_nonneg _
