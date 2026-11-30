import OMAStatements.S_mo_234932

-- Problem: mo-234932
-- Upstream: formal-conjectures statements/mo-234932.lean (declaration OMA.S_mo_234932.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Apply T or its inverse to the sum and use the operator norm bound.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234932.main := by
  intro E ι _ _ T S c v
  have e1 : (T.symm : E →L[ℝ] E) (∑ i ∈ S, c i • T (v i)) = ∑ i ∈ S, c i • v i := by simp
  have e2 : (T : E →L[ℝ] E) (∑ i ∈ S, c i • v i) = ∑ i ∈ S, c i • T (v i) := by simp
  constructor
  · calc ‖∑ i ∈ S, c i • v i‖ = ‖(T.symm : E →L[ℝ] E) (∑ i ∈ S, c i • T (v i))‖ := by rw [e1]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
  · calc ‖∑ i ∈ S, c i • T (v i)‖ = ‖(T : E →L[ℝ] E) (∑ i ∈ S, c i • v i)‖ := by rw [e2]
      _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
