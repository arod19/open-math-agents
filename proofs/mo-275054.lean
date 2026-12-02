import OMAStatements.S_mo_275054

-- Problem: mo-275054
-- Upstream: formal-conjectures statements/mo-275054.lean (declaration OMA.S_mo_275054.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. addOrderOf_zero, ZMod.addOrderOf_one, and addOrderOf divides the group order n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275054.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  refine ⟨addOrderOf_zero, ZMod.addOrderOf_one n, fun x => ?_⟩
  have := addOrderOf_dvd_card (x := x)
  rwa [ZMod.card] at this
