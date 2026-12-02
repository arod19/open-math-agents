import OMAStatements.S_mo_118616

-- Problem: mo-118616
-- Upstream: formal-conjectures statements/mo-118616.lean (declaration OMA.S_mo_118616.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. apply the hypothesis to g^-1, using x g^-1 = g^-1 x in a commutative group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  refine (h g⁻¹).congr fun x => ?_
  rw [mul_comm]
