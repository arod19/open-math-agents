import OMAStatements.S_mo_235203

-- Problem: mo-235203
-- Upstream: formal-conjectures statements/mo-235203.lean (declaration OMA.S_mo_235203.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 1 + a i has real part 1; for z nonzero take u = -z.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨fun a => ?_, fun z => ⟨fun h => ?_, fun hz a u hu => ?_⟩⟩
  · rw [isUnit_iff_ne_zero]
    intro h0
    have := congrArg Complex.re h0
    simp at this
  · by_contra hz
    have := h 1 (-z) (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz))
    simp at this
  · subst hz
    simpa using hu
