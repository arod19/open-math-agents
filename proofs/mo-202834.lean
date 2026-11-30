import OMAStatements.S_mo_202834

-- Problem: mo-202834
-- Upstream: formal-conjectures statements/mo-202834.lean (declaration OMA.S_mo_202834.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sigma(w - z) = -sigma(z - w), so both sides agree.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by
  intro K _ σ z w
  simp only [map_sub]
  ring
