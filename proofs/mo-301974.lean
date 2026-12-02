import OMAStatements.S_mo_301974

-- Problem: mo-301974
-- Upstream: formal-conjectures statements/mo-301974.lean (declaration OMA.S_mo_301974.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp > 0, sin is 2pi-periodic, chain rule for exp(-sin) at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => by rw [Real.sin_add_two_pi], ?_, fun x => hasDerivAt_const _ _⟩
  have := ((Real.hasDerivAt_sin 0).neg).exp
  simpa using this
