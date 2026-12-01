import OMAStatements.S_mo_262133

-- Problem: mo-262133
-- Upstream: formal-conjectures statements/mo-262133.lean (declaration OMA.S_mo_262133.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The average of a constant; expand the squares.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨?_, by ring⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  first | (field_simp; ring) | field_simp
