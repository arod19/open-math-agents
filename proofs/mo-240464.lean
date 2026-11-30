import OMAStatements.S_mo_240464

-- Problem: mo-240464
-- Upstream: formal-conjectures statements/mo-240464.lean (declaration OMA.S_mo_240464.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Both minors zero give a (eh - fg) = c (eh - fg) = 0, so a = c = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h h1 h2
  by_contra hc
  push_neg at hc
  obtain ⟨h3, h4⟩ := hc
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * h4 - f * h3
  have hc' : c * (e * h - f * g) = 0 := by linear_combination g * h4 - h * h3
  have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right h2
  have hc0 : c = 0 := (mul_eq_zero.mp hc').resolve_right h2
  apply h1
  rw [ha0, hc0]
  ring
