import OMAStatements.S_mo_337663

-- Problem: mo-337663
-- Upstream: formal-conjectures statements/mo-337663.lean (declaration OMA.S_mo_337663.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivatives of constants and of -t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨fun x y => ⟨by rw [deriv_const, deriv_const]; ring,
    by rw [(hasDerivAt_neg x).deriv, (hasDerivAt_neg y).deriv]; ring⟩, fun x y u v _ h => by linarith, by norm_num⟩
