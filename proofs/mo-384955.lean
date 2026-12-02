import OMAStatements.S_mo_384955

-- Problem: mo-384955
-- Upstream: formal-conjectures statements/mo-384955.lean (declaration OMA.S_mo_384955.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct 3x3 matrix computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_384955.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_384955.bracket, OMA.S_mo_384955.a, OMA.S_mo_384955.b, OMA.S_mo_384955.c,
      Matrix.mul_apply, Fin.sum_univ_three]
