import OMAStatements.S_mo_99052

-- Problem: mo-99052
-- Upstream: formal-conjectures statements/mo-99052.lean (declaration OMA.S_mo_99052.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take square roots x, y of X, Y; (X + Y - Z)^2 = (2xy)^2 gives Z = (x + y)^2 or (x - y)^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_99052.main := by
  intro X Y Z
  constructor
  · rintro ⟨x, y, z, h, rfl, rfl, rfl⟩
    have hz : z = -(x + y) := by linear_combination h
    subst hz
    ring
  · intro h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq X (by norm_num : 0 < 2)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq Y (by norm_num : 0 < 2)
    subst hx hy
    have h3 : (x ^ 2 + y ^ 2 - Z - 2 * x * y) * (x ^ 2 + y ^ 2 - Z + 2 * x * y) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact ⟨x, -y, y - x, by ring, rfl, by ring, by linear_combination h4⟩
    · exact ⟨x, y, -(x + y), by ring, rfl, rfl, by linear_combination h4⟩
