import OMAStatements.S_mo_442862

-- Problem: mo-442862
-- Upstream: formal-conjectures statements/mo-442862.lean (declaration OMA.S_mo_442862.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. V has zero derivative, so it is constant, equal to V 0 = 0; then Y has zero derivative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_442862.main := by
  intro E _ _ Y V hY hV h0
  have hVc := is_const_of_deriv_eq_zero (fun t => (hV t).differentiableAt) (fun t => (hV t).deriv)
  have hV0 : ∀ t, V t = 0 := fun t => (hVc t 0).trans (h0 0 le_rfl)
  exact ⟨hV0, is_const_of_deriv_eq_zero (fun t => (hY t).differentiableAt) (fun t => by rw [(hY t).deriv, hV0])⟩
