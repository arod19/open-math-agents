import OMAStatements.S_mo_239660

-- Problem: mo-239660
-- Upstream: formal-conjectures statements/mo-239660.lean (declaration OMA.S_mo_239660.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check; binomial identity by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239660.main := by
  exact ⟨by decide, by decide, by decide, by decide, fun p => by ring⟩
