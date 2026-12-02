import OMAStatements.S_mo_445547

-- Problem: mo-445547
-- Upstream: formal-conjectures statements/mo-445547.lean (declaration OMA.S_mo_445547.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Vandermonde determinant is nonzero for injective nodes, so the rows are linearly independent.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  intro n t ht
  have h := (Matrix.det_vandermonde_ne_zero_iff).mpr ht
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.vandermonde t)).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h))
