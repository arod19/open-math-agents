import OMAStatements.S_mo_239233

-- Problem: mo-239233
-- Upstream: formal-conjectures statements/mo-239233.lean (declaration OMA.S_mo_239233.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (1+r)/2 is a root of x^2 - x - 1 when r^2 = 5; finite checks in ZMod 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239233.main := by
  refine ⟨fun r hr => ⟨by linear_combination hr / 4, by ring⟩, by decide, by decide, by decide⟩
