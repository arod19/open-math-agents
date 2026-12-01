import OMAStatements.S_mo_181135

-- Problem: mo-181135
-- Upstream: formal-conjectures statements/mo-181135.lean (declaration OMA.S_mo_181135.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The operator acts entrywise as multiplication by a nonzero sum, so the solution is the entrywise quotient and it is unique.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F hs
  have entry : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (i l : Fin n),
      OMA.S_mo_181135.op a b X i l = X i l * ∑ j, a j i * b j l := by
    intro X i l
    simp only [OMA.S_mo_181135.op, Matrix.sum_apply, Matrix.diagonal_transpose, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have sol : ∀ X, OMA.S_mo_181135.op a b X = F → ∀ i l, X i l = F i l / ∑ j, a j i * b j l := by
    intro X hX i l
    rw [eq_div_iff (hs i l), ← entry, hX]
  refine ⟨⟨Matrix.of fun i l => F i l / ∑ j, a j i * b j l, ?_, ?_⟩, sol⟩
  · ext i l
    rw [entry, Matrix.of_apply, div_mul_cancel₀ _ (hs i l)]
  · intro Y hY
    ext i l
    rw [Matrix.of_apply]
    exact sol Y hY i l
