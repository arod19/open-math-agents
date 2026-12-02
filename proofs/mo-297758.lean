import OMAStatements.S_mo_297758

-- Problem: mo-297758
-- Upstream: formal-conjectures statements/mo-297758.lean (declaration OMA.S_mo_297758.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct 2x2 matrix computation with I^2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297758.main := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> (try ring_nf) <;> (try simp [Complex.I_sq]) <;> (try ring)
