import OMAStatements.S_mo_230847

-- Problem: mo-230847
-- Upstream: formal-conjectures statements/mo-230847.lean (declaration OMA.S_mo_230847.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det Q = z conj z + w conj w = |z|^2 + |w|^2, which is positive unless z = w = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230847.main := by
  intro z w
  have hd : Matrix.det (OMA.S_mo_230847.Q z w) = ((Complex.normSq z + Complex.normSq w : ℝ) : ℂ) := by
    rw [OMA.S_mo_230847.Q, Matrix.det_fin_two_of]
    push_cast
    rw [← Complex.mul_conj, ← Complex.mul_conj]
    ring
  refine ⟨hd, fun h => ?_⟩
  rw [hd, Ne, Complex.ofReal_eq_zero]
  rcases h with h | h
  · have := Complex.normSq_pos.mpr h
    have := Complex.normSq_nonneg w
    linarith
  · have := Complex.normSq_pos.mpr h
    have := Complex.normSq_nonneg z
    linarith
