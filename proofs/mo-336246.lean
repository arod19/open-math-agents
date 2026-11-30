import OMAStatements.S_mo_336246

-- Problem: mo-336246
-- Upstream: formal-conjectures statements/mo-336246.lean (declaration OMA.S_mo_336246.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Triangle inequality forces both bounds to be equalities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336246.main := by
  intro M _ p q r a b c h1 h2 h3
  have := dist_triangle p q r
  exact ⟨by linarith, by linarith⟩
