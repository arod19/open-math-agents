import OMAStatements.S_mo_307034

-- Problem: mo-307034
-- Upstream: formal-conjectures statements/mo-307034.lean (declaration OMA.S_mo_307034.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check in ZMod 3 (decide).
-/

theorem OMA.solution : type_of% @OMA.S_mo_307034.main := by
  refine ⟨by decide, by decide, by decide, by decide⟩
