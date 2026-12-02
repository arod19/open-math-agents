import OMAStatements.S_mo_140635

-- Problem: mo-140635
-- Upstream: formal-conjectures statements/mo-140635.lean (declaration OMA.S_mo_140635.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (-1)^(2n) = 1 and log(2n+1) tends to infinity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140635.main := by
  have h : (fun n : ℕ => (-1 : ℝ) ^ (2 * n) * Real.log (2 * n + 1)) =
      fun n : ℕ => Real.log (2 * n + 1) := by
    funext n; rw [pow_mul]; norm_num
  rw [h]
  refine Real.tendsto_log_atTop.comp ?_
  refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith
