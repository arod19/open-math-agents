import OMAStatements.S_mo_306887

-- Problem: mo-306887
-- Upstream: formal-conjectures statements/mo-306887.lean (declaration OMA.S_mo_306887.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. R >= 1/g > 0, so 1/R <= g.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306887.main := by
  intro m a l g hl hg
  dsimp only
  have hS : 0 ≤ ∑ i, a i ^ 2 / l i := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hl i).le)
  have hR : 1 / g ≤ (∑ i, a i ^ 2 / l i) + 1 / g := by linarith
  have hg' : 0 < 1 / g := by positivity
  have hRpos : 0 < (∑ i, a i ^ 2 / l i) + 1 / g := lt_of_lt_of_le hg' hR
  refine ⟨one_div_pos.mpr hRpos, ?_⟩
  rw [div_le_iff₀ hRpos]
  calc (1 : ℝ) = g * (1 / g) := by field_simp
    _ ≤ g * ((∑ i, a i ^ 2 / l i) + 1 / g) := mul_le_mul_of_nonneg_left hR hg.le
