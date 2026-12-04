import OMAStatements.S_mo_258906

-- Problem: mo-258906
-- Upstream: formal-conjectures statements/mo-258906.lean (declaration OMA.S_mo_258906.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. both sides equal f x * f y by idempotence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  rw [map_mul, map_mul, hid, hid]
