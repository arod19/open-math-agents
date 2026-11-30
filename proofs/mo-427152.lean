import OMAStatements.S_mo_427152

-- Problem: mo-427152
-- Upstream: formal-conjectures statements/mo-427152.lean (declaration OMA.S_mo_427152.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The constant -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_427152.main := by
  refine ⟨fun _ => -1, contDiff_const, fun x => rfl, fun x => by simp, by simp⟩
