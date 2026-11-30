import OMAStatements.S_mo_239284

-- Problem: mo-239284
-- Upstream: formal-conjectures statements/mo-239284.lean (declaration OMA.S_mo_239284.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the polynomial; divisibility of small integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239284.main := by
  exact ⟨by ring, by norm_num, by norm_num⟩
