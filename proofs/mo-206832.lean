import OMAStatements.S_mo_206832

-- Problem: mo-206832
-- Upstream: formal-conjectures statements/mo-206832.lean (declaration OMA.S_mo_206832.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take t = min(1/2, eps/8); the three distances are at most 2t, 2t and 3t (sqrt monotone), sum 7t < eps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  obtain ⟨t, t0, t1, t2⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ t ≤ ε / 8 :=
    ⟨min (1 / 2) (ε / 8), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨t, t0, by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have h1 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 - t, 1 + t) ≤ 2 * t := by
    unfold OMA.S_mo_206832.euclid
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])).trans_eq (Real.sqrt_sq (by linarith))
  have h2 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 + t, 1 - t) ≤ 2 * t := by
    unfold OMA.S_mo_206832.euclid
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])).trans_eq (Real.sqrt_sq (by linarith))
  have h3 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 + t, 1 + t) ≤ 3 * t := by
    unfold OMA.S_mo_206832.euclid
    exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])).trans_eq (Real.sqrt_sq (by linarith))
  linarith
