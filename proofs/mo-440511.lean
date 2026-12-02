import OMAStatements.S_mo_440511

-- Problem: mo-440511
-- Upstream: formal-conjectures statements/mo-440511.lean (declaration OMA.S_mo_440511.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. lipschitzWith_iff_dist_le_mul with y = x+h.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h x t
    have := h (x + t) x
    simpa [Real.dist_eq] using this
  · intro h x y
    have := h y (x - y)
    rw [add_sub_cancel] at this
    rw [Real.dist_eq, Real.dist_eq]
    exact this
