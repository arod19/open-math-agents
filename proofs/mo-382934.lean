import OMAStatements.S_mo_382934

-- Problem: mo-382934
-- Upstream: formal-conjectures statements/mo-382934.lean (declaration OMA.S_mo_382934.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. subtract the n=0 and n=1 equations: conj(z) b = 0 and z a = 0, with z nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382934.main := by
  intro z a b hz h
  obtain ⟨h0a, h0b⟩ := h 0
  obtain ⟨h1a, h1b⟩ := h 1
  push_cast at h0a h0b h1a h1b
  have hb : star z * b = 0 := by linear_combination h0a - h1a
  have ha : z * a = 0 := by linear_combination h1b - h0b
  have hz' : star z ≠ 0 := star_ne_zero.mpr hz
  exact ⟨(mul_eq_zero.mp ha).resolve_left hz, (mul_eq_zero.mp hb).resolve_left hz'⟩
