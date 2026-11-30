import OMAStatements.S_mo_354730

-- Problem: mo-354730
-- Upstream: formal-conjectures statements/mo-354730.lean (declaration OMA.S_mo_354730.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp_add, chain rule, exp(-t) < 1 for t > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_, fun t ht => ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩⟩
  exact (hasDerivAt_neg t).exp.congr_deriv (by ring)
