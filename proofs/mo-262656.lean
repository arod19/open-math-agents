import OMAStatements.S_mo_262656

-- Problem: mo-262656
-- Upstream: formal-conjectures statements/mo-262656.lean (declaration OMA.S_mo_262656.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Constant functions: integrable, integral 1, derivative 0, limit 1, not 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262656.main := by
  refine ⟨intervalIntegrable_const, by simp, fun x => hasDerivAt_const x 1, tendsto_const_nhds, ?_⟩
  rw [tendsto_const_nhds_iff]
  norm_num
