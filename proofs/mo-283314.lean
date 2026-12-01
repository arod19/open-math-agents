import OMAStatements.S_mo_283314

-- Problem: mo-283314
-- Upstream: formal-conjectures statements/mo-283314.lean (declaration OMA.S_mo_283314.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Product and difference rules for derivatives.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  exact ⟨_, hfp.sub (hw.mul hf), by ring⟩
