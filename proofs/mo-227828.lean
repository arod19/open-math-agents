import OMAStatements.S_mo_227828

-- Problem: mo-227828
-- Upstream: formal-conjectures statements/mo-227828.lean (declaration OMA.S_mo_227828.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. mu lives on the countable set s, which has nu-measure 0 since nu has no atoms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  refine ⟨sᶜ, hs.measurableSet.compl, hμ, ?_⟩
  rw [compl_compl]
  exact hs.measure_zero ν
