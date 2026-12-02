import OMAStatements.S_mo_238894

-- Problem: mo-238894
-- Upstream: formal-conjectures statements/mo-238894.lean (declaration OMA.S_mo_238894.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. evaluate the 2x2 stochastic matrix sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238894.main := by
  intro p hp hp'
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_⟩
  · unfold OMA.S_mo_238894.transition
    split_ifs <;> linarith
  · fin_cases i <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two]
  · fin_cases j <;> simp [OMA.S_mo_238894.transition, Fin.sum_univ_two] <;> ring
  · simp [OMA.S_mo_238894.transition, Fin.sum_univ_two] <;> ring
