import OMAStatements.S_arxiv_2610_23785

-- Problem: arxiv-2610.23785
-- Upstream: formal-conjectures statements/arxiv-2610.23785.lean (declaration OMA.S_arxiv_2610_23785.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. both sides reduce to 4 times and 2 to the alpha times the norm power; 2 to the alpha exceeds 4.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_23785.main := by
  intro X _ _ x α hx hα
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hα0 : α ≠ 0 := by linarith
  have h2 : ‖x + x‖ = 2 * ‖x‖ := by
    rw [← two_smul ℝ x, norm_smul]
    norm_num
  rw [norm_neg, add_sub_cancel_right, sub_self, neg_add_cancel, norm_zero, Real.zero_rpow hα0, h2,
    Real.mul_rpow (by norm_num) hn.le]
  have hp : 0 < ‖x‖ ^ α := Real.rpow_pos_of_pos hn α
  have h4 : (4 : ℝ) < 2 ^ α := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
    rw [Real.rpow_two] at h
    norm_num at h
    exact h
  nlinarith
