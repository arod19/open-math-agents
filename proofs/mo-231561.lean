import OMAStatements.S_mo_231561

-- Problem: mo-231561
-- Upstream: formal-conjectures statements/mo-231561.lean (declaration OMA.S_mo_231561.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. v = (u - 1)/2 and u = 2 v + 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231561.main := by
  intro K _ h2
  have hi : (2 : K) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨(u - 1) * 2⁻¹, ?_⟩
    linear_combination (2⁻¹ : K) ^ 2 * hu + (-(1 + u) * 2⁻¹ - 1) * hi
  · rintro ⟨v, hv⟩
    exact ⟨2 * v + 1, by linear_combination 4 * hv⟩
