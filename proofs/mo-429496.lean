import OMAStatements.S_mo_429496

-- Problem: mo-429496
-- Upstream: formal-conjectures statements/mo-429496.lean (declaration OMA.S_mo_429496.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. case split on the signs of x, x-1, z, z-1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429496.main := by
  intro x
  constructor
  · intro h
    have h0 := h 0
    simp at h0
    refine ⟨?_, ?_⟩ <;> rcases abs_cases x with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases (x - 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> linarith
  · rintro ⟨h0, h1⟩ z
    rw [abs_of_nonneg h0, abs_of_nonpos (by linarith : x - 1 ≤ 0)]
    rcases abs_cases z with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases (z - 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> linarith
