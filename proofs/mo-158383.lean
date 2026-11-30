import OMAStatements.S_mo_158383

-- Problem: mo-158383
-- Upstream: formal-conjectures statements/mo-158383.lean (declaration OMA.S_mo_158383.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The set where |f| <= M is closed and contains s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158383.main := by
  intro α _ s f hf M hM x hx
  have hc : IsClosed {y | |f y| ≤ M} := isClosed_le (by fun_prop) continuous_const
  exact closure_minimal (fun y hy => hM y hy) hc hx
