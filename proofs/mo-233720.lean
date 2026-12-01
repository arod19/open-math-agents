import OMAStatements.S_mo_233720

-- Problem: mo-233720
-- Upstream: formal-conjectures statements/mo-233720.lean (declaration OMA.S_mo_233720.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Pythagoras; the norm grows exactly when y is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233720.main := by
  intro E _ _ x y h
  have hp : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [sq, sq, sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real h
  refine ⟨hp, ⟨fun hlt hy => ?_, fun hy => ?_⟩⟩
  · subst hy
    simp at hlt
  · have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
    by_contra hle
    push_neg at hle
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [hp, this, hy']
