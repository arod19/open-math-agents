import OMAStatements.S_mo_428490

-- Problem: mo-428490
-- Upstream: formal-conjectures statements/mo-428490.lean (declaration OMA.S_mo_428490.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct computation in ZMod 43 (decide).
-/

theorem OMA.solution : type_of% @OMA.S_mo_428490.main := by
  refine ⟨by norm_num, by norm_num, by decide⟩
