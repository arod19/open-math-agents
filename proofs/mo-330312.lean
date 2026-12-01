import OMAStatements.S_mo_330312

-- Problem: mo-330312
-- Upstream: formal-conjectures statements/mo-330312.lean (declaration OMA.S_mo_330312.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Diagonal entry (j, j) of u* u is the sum of the entries of column j.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hu h j
  have h1 : ∀ i j, star (u i j) = u i j := fun i j => (hu i j).1
  have h2 : ∀ i j, u i j * u i j = u i j := fun i j => (hu i j).2
  have := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  simp only [Matrix.conjTranspose_apply, h1, h2] at this
  exact this
