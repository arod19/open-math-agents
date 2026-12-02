import OMAStatements.S_mo_462837

-- Problem: mo-462837
-- Upstream: formal-conjectures statements/mo-462837.lean (declaration OMA.S_mo_462837.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. coordinate * (2t^2 y + 1 - 2tx) = 1 on the fiber; solve for x, y from z and z^-1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462837.main := by
  intro t ht
  have key : ∀ p : ℂ × ℂ, OMA.S_mo_462837.fiberEquation t p →
      OMA.S_mo_462837.coordinate t p * (2 * t ^ 2 * p.2 + 1 - 2 * t * p.1) = 1 := by
    rintro ⟨x, y⟩ hp
    simp only [OMA.S_mo_462837.fiberEquation, OMA.S_mo_462837.coordinate] at hp ⊢
    linear_combination (-4 * t ^ 2) * hp
  refine ⟨fun p hp h0 => ?_, fun z hz => ?_⟩
  · have := key p hp
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · refine ⟨((z - z⁻¹) / (4 * t), ((z + z⁻¹) / 2 - 1) / (2 * t ^ 2)), ⟨?_, ?_⟩, ?_⟩
    · simp only [OMA.S_mo_462837.fiberEquation]
      field_simp
      ring
    · simp only [OMA.S_mo_462837.coordinate]
      field_simp
      ring
    · rintro ⟨x, y⟩ ⟨hp, hc⟩
      have k := key (x, y) hp
      simp only [OMA.S_mo_462837.coordinate] at hc k
      rw [hc] at k
      have hzinv : 2 * t ^ 2 * y + 1 - 2 * t * x = z⁻¹ := eq_inv_of_mul_eq_one_right k
      refine Prod.ext ?_ ?_
      · show x = (z - z⁻¹) / (4 * t)
        rw [← hzinv, ← hc]
        field_simp
        ring
      · show y = ((z + z⁻¹) / 2 - 1) / (2 * t ^ 2)
        rw [← hzinv, ← hc]
        field_simp
        ring
