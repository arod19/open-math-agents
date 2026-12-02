import OMAStatements.S_mo_428945

-- Problem: mo-428945
-- Upstream: formal-conjectures statements/mo-428945.lean (declaration OMA.S_mo_428945.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_428945.main := by
  refine ⟨by decide, by decide⟩
