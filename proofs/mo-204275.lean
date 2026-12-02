import OMAStatements.S_mo_204275

-- Problem: mo-204275
-- Upstream: formal-conjectures statements/mo-204275.lean (declaration OMA.S_mo_204275.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. inverse stereographic projection: clear the denominator 1 + s^2 + t^2, and 1 + w = 2/(1+s^2+t^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have hD : 0 < 1 + s ^ 2 + t ^ 2 := by positivity
  have h1w : 1 + (1 - s ^ 2 - t ^ 2) / (1 + s ^ 2 + t ^ 2) = 2 / (1 + s ^ 2 + t ^ 2) := by
    field_simp; ring
  simp only [OMA.S_mo_204275.u, OMA.S_mo_204275.v, OMA.S_mo_204275.w]
  rw [h1w]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
