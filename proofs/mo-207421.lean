import OMAStatements.S_mo_207421

-- Problem: mo-207421
-- Upstream: formal-conjectures statements/mo-207421.lean (declaration OMA.S_mo_207421.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Cramer's rule; uniqueness by eliminating each unknown.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207421.main := by
  intro a b c ap bp cp h
  have hu : (a * bp - ap * b) * (a * bp - ap * b)⁻¹ = 1 := mul_inv_cancel₀ h
  refine ⟨((b * cp - bp * c) / (a * bp - ap * b), (ap * c - a * cp) / (a * bp - ap * b)), ⟨?_, ?_⟩, ?_⟩
  · linear_combination (-c) * hu
  · linear_combination (-cp) * hu
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    refine Prod.ext ?_ ?_
    · show x = _
      rw [eq_div_iff h]
      linear_combination bp * h1 - b * h2
    · show y = _
      rw [eq_div_iff h]
      linear_combination a * h2 - ap * h1
