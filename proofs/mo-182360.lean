import OMAStatements.S_mo_182360

-- Problem: mo-182360
-- Upstream: formal-conjectures statements/mo-182360.lean (declaration OMA.S_mo_182360.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Not all coefficients vanish because the sum of squares is positive; each identity is sin^2 + cos^2 = 1 times a constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk hsum
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hcon
    simp only [not_or, not_not, ne_eq] at hcon
    obtain ⟨hb, ha, hd, hc⟩ := hcon
    have hb' : b = 0 := by linarith
    have hd' : d = 0 := by
      rcases mul_eq_zero.mp (show k * d = 0 by linarith) with h | h
      · linarith
      · exact h
    have hc' : c = 0 := by
      rcases mul_eq_zero.mp hc with h | h
      · linarith
      · exact h
    rw [ha, hb', hc', hd'] at hsum
    norm_num at hsum
  · linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq t
  · linear_combination (c ^ 2 + d ^ 2) * Real.sin_sq_add_cos_sq (k * t)
