import OMAStatements.S_mo_236590

-- Problem: mo-236590
-- Upstream: formal-conjectures statements/mo-236590.lean (declaration OMA.S_mo_236590.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Multiply through by u^4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have key : v ^ 2 - (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) =
      u ^ 4 * ((v / u ^ 2) ^ 2 - (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3)) := by
    first | (field_simp; ring) | field_simp
  constructor
  · intro h
    have h0 : v ^ 2 - (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) = 0 := by rw [key, h, sub_self, mul_zero]
    linear_combination h0
  · intro h
    have h4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
    have h0 : u ^ 4 * ((v / u ^ 2) ^ 2 - (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3)) = 0 := by
      rw [← key]
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h4)
