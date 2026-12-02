import OMAStatements.S_mo_164861

-- Problem: mo-164861
-- Upstream: formal-conjectures statements/mo-164861.lean (declaration OMA.S_mo_164861.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cos(a - b) = cos a cos b + sin a sin b makes the matrix V V^T with V of rank <= 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_164861.main := by
  intro n θ
  refine ⟨fun i => by simp [OMA.S_mo_164861.gram], fun i j => ?_, fun i j k => ?_⟩
  · simp only [OMA.S_mo_164861.gram]
    rw [← Real.cos_neg, neg_sub]
  · simp only [OMA.S_mo_164861.gram, Real.cos_sub]
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.tail_cons, Matrix.head_fin_const]
    ring
