import OMAStatements.S_mo_227954

-- Problem: mo-227954
-- Upstream: formal-conjectures statements/mo-227954.lean (declaration OMA.S_mo_227954.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. choose a pointwise argmin over the finite nonempty Fin (k+1); weights are nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227954.main := by
  intro n k g weight hw
  have h : ∀ t, ∃ v, ∀ w, g t v ≤ g t w := fun t => Finite.exists_min (g t)
  choose u hu using h
  exact ⟨u, hu, fun v => Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hu t (v t)) (hw t)⟩
