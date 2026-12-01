import OMAStatements.S_mo_299754

-- Problem: mo-299754
-- Upstream: formal-conjectures statements/mo-299754.lean (declaration OMA.S_mo_299754.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Cancel the nonzero value f x to get Y(1) = 1 and multiplicativity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_299754.main := by
  intro G X _ _ f Y hY ⟨x, hx⟩
  have h1 : Y 1 = 1 := by
    have h := hY 1 x
    rw [one_smul] at h
    exact mul_right_cancel₀ hx (by rw [one_mul]; exact h.symm)
  have hm : ∀ g h, Y (g * h) = Y g * Y h := fun g h =>
    mul_right_cancel₀ hx (by rw [← hY, mul_smul, hY, hY, mul_assoc])
  have hn : ∀ g, Y g ≠ 0 := fun g h0 => by
    have h := hm g g⁻¹
    rw [mul_inv_cancel, h1, h0, zero_mul] at h
    exact one_ne_zero h
  exact ⟨h1, hm, hn⟩
