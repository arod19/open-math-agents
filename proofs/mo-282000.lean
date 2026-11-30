import OMAStatements.S_mo_282000

-- Problem: mo-282000
-- Upstream: formal-conjectures statements/mo-282000.lean (declaration OMA.S_mo_282000.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Case split on a = 0 and b = 0; otherwise p = 1, r = a, s = b, q = c / a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282000.main := by
  intro K _ a b c d
  constructor
  · intro h
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        exact ⟨0, 1, c, d, by ring, by ring, by ring, by ring⟩
      · have hc : c = 0 := by
          have h0 : b * c = 0 := by rw [← h]; ring
          exact (mul_eq_zero.mp h0).resolve_left hb
        subst hc
        exact ⟨1, d / b, 0, b, by ring, by ring, by ring, by field_simp⟩
    · refine ⟨1, c / a, a, b, by ring, by ring, by field_simp, ?_⟩
      field_simp
      linear_combination h
  · rintro ⟨p, q, r, s, rfl, rfl, rfl, rfl⟩
    ring
