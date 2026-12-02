import OMAStatements.S_mo_453065

-- Problem: mo-453065
-- Upstream: formal-conjectures statements/mo-453065.lean (declaration OMA.S_mo_453065.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f odd gives f 0 = 0, and the integral of an odd function over R is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_453065.main := by
  intro f σ hσ hodd
  have h0 : f 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hint : (∫ s : ℝ, f s * Real.exp (-((s - 0) ^ 2) / (2 * σ ^ 2))) = 0 := by
    simp only [sub_zero]
    have := MeasureTheory.integral_neg_eq_self
      (fun s : ℝ => f s * Real.exp (-(s ^ 2) / (2 * σ ^ 2))) MeasureTheory.volume
    simp only [hodd, neg_mul, neg_sq, MeasureTheory.integral_neg] at this
    linarith
  rw [h0, hint]
  simp
