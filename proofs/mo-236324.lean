import OMAStatements.S_mo_236324

-- Problem: mo-236324
-- Upstream: formal-conjectures statements/mo-236324.lean (declaration OMA.S_mo_236324.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. test the bilinear identity on standard basis vectors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236324.main := by
  intro n r t
  constructor
  · rintro rfl x y
    simp [Matrix.add_apply, Matrix.transpose_apply]
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa [Pi.single_apply, ite_mul, Finset.sum_ite_eq'] using this
