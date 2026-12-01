import OMAStatements.S_mo_222682

-- Problem: mo-222682
-- Upstream: formal-conjectures statements/mo-222682.lean (declaration OMA.S_mo_222682.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a + d = 0 contradicts the determinant; otherwise b = c = 0 and a = d = +-1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 h5
  have hs : a + d ≠ 0 := by
    intro hs
    have hd : d = -a := by linear_combination hs
    subst hd
    have h0 : (2 : ℂ) = 0 := by linear_combination -h1 - h5
    norm_num at h0
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right hs
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right hs
  subst hb hc
  have hd : a * d = 1 := by linear_combination h5
  have ha : (a - 1) * (a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp ha with e | e
  · left
    exact ⟨by linear_combination e, rfl, rfl, by linear_combination hd - d * e⟩
  · right
    exact ⟨by linear_combination e, rfl, rfl, by linear_combination d * e - hd⟩
