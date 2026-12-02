import OMAStatements.S_mo_232551

-- Problem: mo-232551
-- Upstream: formal-conjectures statements/mo-232551.lean (declaration OMA.S_mo_232551.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |u| = 1 makes z -> u z + v distance-preserving; the inverse is w -> (w - v)/u.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232551.main := by
  intro u v hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    norm_num at hu
  refine ⟨Isometry.of_dist_eq fun z w => ?_, ⟨fun z w h => ?_, fun w => ⟨(w - v) / u, ?_⟩⟩⟩
  · rw [dist_eq_norm, dist_eq_norm, show u * z + v - (u * w + v) = u * (z - w) by ring, norm_mul, hu,
      one_mul]
  · simp only at h
    exact mul_left_cancel₀ hu0 (add_right_cancel h)
  · simp only
    field_simp
    ring
