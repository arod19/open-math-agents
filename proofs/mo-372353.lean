import OMAStatements.S_mo_372353

-- Problem: mo-372353
-- Upstream: formal-conjectures statements/mo-372353.lean (declaration OMA.S_mo_372353.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each term is negative because exp is increasing; the sum is over a nonempty range.
-/

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  apply Finset.sum_neg
  · intro j _
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hlt : -((2 * (j : ℝ) + 2) ^ 2) < -((2 * (j : ℝ) + 1) ^ 2) := by nlinarith
    have := Real.exp_lt_exp.mpr hlt
    linarith
  · exact ⟨0, Finset.mem_range.mpr hn⟩
