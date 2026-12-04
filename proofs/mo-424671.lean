import OMAStatements.S_mo_424671

-- Problem: mo-424671
-- Upstream: formal-conjectures statements/mo-424671.lean (declaration OMA.S_mo_424671.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct 2x2 computation; cos(-t) = cos t, sin(-t) = -sin t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424671.main := by
  dsimp only
  refine ⟨?_, ?_, fun t => ?_, by decide⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
