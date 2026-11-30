import OMAStatements.S_mo_150688

-- Problem: mo-150688
-- Upstream: formal-conjectures statements/mo-150688.lean (declaration OMA.S_mo_150688.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_150688.main := fun _ _ => ⟨0, fun _ _ => rfl, by simp⟩
