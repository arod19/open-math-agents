import OMAStatements.S_mo_350703

-- Problem: mo-350703
-- Upstream: formal-conjectures statements/mo-350703.lean (declaration OMA.S_mo_350703.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Evaluate at (1,0), (0,1), (1,1): ac = 0, bd = 0, ad + bc = 1; split on a = 0 or c = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350703.main := by
  intro a b c d h
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  simp only [mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul] at h1 h2 h3
  rcases mul_eq_zero.mp h1 with rfl | rfl
  · have hbc : b * c = 1 := by linear_combination h3 - h2
    have hb : b ≠ 0 := by rintro rfl; simp at hbc
    have hd : d = 0 := (mul_eq_zero.mp h2).resolve_left hb
    exact Or.inr ⟨rfl, hd, hbc⟩
  · have had : a * d = 1 := by linear_combination h3 - h2
    have hd : d ≠ 0 := by rintro rfl; simp at had
    have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hd
    exact Or.inl ⟨hb, rfl, had⟩
