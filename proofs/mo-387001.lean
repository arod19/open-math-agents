import OMAStatements.S_mo_387001

-- Problem: mo-387001
-- Upstream: formal-conjectures statements/mo-387001.lean (declaration OMA.S_mo_387001.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. swapping two columns negates det, and equal columns give det 0; the integral is linear.
-/

theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have h1 : ∀ p, (OMA.S_mo_387001.columns (Y p) (X p) (Z p)).det =
      -(OMA.S_mo_387001.columns (X p) (Y p) (Z p)).det := by
    intro p
    simp [Matrix.det_fin_three, OMA.S_mo_387001.columns]
    try ring
  have h2 : ∀ p, (OMA.S_mo_387001.columns (X p) (X p) (Z p)).det = 0 := by
    intro p
    simp [Matrix.det_fin_three, OMA.S_mo_387001.columns]
    try ring
  unfold OMA.S_mo_387001.F
  simp_rw [h1, h2, MeasureTheory.integral_neg, neg_neg, MeasureTheory.integral_zero]
  exact ⟨trivial, trivial⟩
