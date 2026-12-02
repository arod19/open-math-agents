import OMAStatements.S_mo_239959

-- Problem: mo-239959
-- Upstream: formal-conjectures statements/mo-239959.lean (declaration OMA.S_mo_239959.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239959.main := by
  refine ⟨by decide, by decide, by norm_num⟩
