import OMAStatements.S_mo_160324

-- Problem: mo-160324
-- Upstream: formal-conjectures statements/mo-160324.lean (declaration OMA.S_mo_160324.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f f - g g = f (f - g) + (f - g) g, then the triangle inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_160324.main := by
  intro A _ f g M hf hg
  have e : f * f - g * g = f * (f - g) + (f - g) * g := by noncomm_ring
  rw [e]
  have h0 : 0 ≤ ‖f - g‖ := norm_nonneg _
  calc ‖f * (f - g) + (f - g) * g‖ ≤ ‖f * (f - g)‖ + ‖(f - g) * g‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖f - g‖ + ‖f - g‖ * ‖g‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ M * ‖f - g‖ + ‖f - g‖ * M :=
        add_le_add (mul_le_mul_of_nonneg_right hf h0) (mul_le_mul_of_nonneg_left hg h0)
    _ = 2 * M * ‖f - g‖ := by ring
