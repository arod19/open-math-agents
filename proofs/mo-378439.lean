import OMAStatements.S_mo_378439

-- Problem: mo-378439
-- Upstream: formal-conjectures statements/mo-378439.lean (declaration OMA.S_mo_378439.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u(x, y) = y has vanishing second derivatives.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  simp [OMA.S_mo_378439.u]
