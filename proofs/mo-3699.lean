import OMAStatements.S_mo_3699

-- Problem: mo-3699
-- Upstream: formal-conjectures statements/mo-3699.lean (declaration OMA.S_mo_3699.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cos(phi - theta) <= 1 after multiplying by cos theta; cos^2 + sin^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_3699.main := by
  intro θ φ hc
  constructor
  · have key : Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ ≤ 1 := by
      rw [← Real.cos_sub]; exact Real.cos_le_one _
    have e : Real.cos φ + Real.sin φ * (Real.sin θ / Real.cos θ) =
        (Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ) / Real.cos θ := by
      first | (field_simp; ring) | field_simp
    rw [e]
    exact div_le_div_of_nonneg_right key hc.le
  · intro hc'
    first
      | (field_simp; linear_combination Real.cos_sq_add_sin_sq φ)
      | (field_simp; linear_combination Real.sin_sq_add_cos_sq φ)
      | (rw [eq_div_iff hc'.ne']; field_simp; linear_combination Real.cos_sq_add_sin_sq φ)
