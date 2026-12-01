import OMAStatements.S_mo_342501

-- Problem: mo-342501
-- Upstream: formal-conjectures statements/mo-342501.lean (declaration OMA.S_mo_342501.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Pick e with f e = 1; g t = t e is a continuous linear right inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_342501.main := by
  intro E _ _ f hf
  obtain ⟨e, he⟩ := hf 1
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ e, fun t => ?_,
    (ContinuousLinearMap.toSpanSingleton ℝ e).uniformContinuous⟩
  simp [ContinuousLinearMap.toSpanSingleton_apply, he]
