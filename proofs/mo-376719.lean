import OMAStatements.S_mo_376719

-- Problem: mo-376719
-- Upstream: formal-conjectures statements/mo-376719.lean (declaration OMA.S_mo_376719.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sl2 matrices: [E,F] = H, [H,E] = 2E, [H,F] = -2F; evaluate eta.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : OMA.S_mo_376719.bracket OMA.S_mo_376719.E OMA.S_mo_376719.F = OMA.S_mo_376719.H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_376719.bracket, OMA.S_mo_376719.E, OMA.S_mo_376719.F, OMA.S_mo_376719.H,
        Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hEF, by norm_num [OMA.S_mo_376719.eta, OMA.S_mo_376719.E],
    by norm_num [OMA.S_mo_376719.eta, OMA.S_mo_376719.F], by norm_num [OMA.S_mo_376719.eta, OMA.S_mo_376719.H],
    by rw [hEF]; norm_num [OMA.S_mo_376719.eta, OMA.S_mo_376719.H], ?_, ?_⟩ <;>
    norm_num [OMA.S_mo_376719.eta, OMA.S_mo_376719.bracket, OMA.S_mo_376719.H, OMA.S_mo_376719.E,
      OMA.S_mo_376719.F, Matrix.mul_apply, Fin.sum_univ_two]
