import OMAStatements.S_mo_299405

-- Problem: mo-299405
-- Upstream: formal-conjectures statements/mo-299405.lean (declaration OMA.S_mo_299405.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. log of the Gaussian density, summed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299405.main := by
  intro n x
  have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h : ∀ i, Real.log (OMA.S_mo_299405.density (x i)) = -(x i) ^ 2 / 2 - Real.log (Real.sqrt (2 * Real.pi)) :=
    fun i => by
      simp only [OMA.S_mo_299405.density]
      rw [Real.log_div (Real.exp_pos _).ne' hs, Real.log_exp]
  simp only [h]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    Finset.sum_neg_distrib]
  ring
