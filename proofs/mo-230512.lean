import OMAStatements.S_mo_230512

-- Problem: mo-230512
-- Upstream: formal-conjectures statements/mo-230512.lean (declaration OMA.S_mo_230512.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take i = 1, j = N in the hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230512.main := by
  intro R _ N U hN h
  exact h 1 N le_rfl le_rfl (by omega)
