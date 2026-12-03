import OMAStatements.S_mo_264814

-- Problem: mo-264814
-- Upstream: formal-conjectures statements/mo-264814.lean (declaration OMA.S_mo_264814.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the sums are 2a + d k for k in [0, 2n], distinct since d > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_264814.main := by
  intro a d n hd
  show ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).image
    (fun ij => (a + d * ij.1) + (a + d * ij.2))).card = 2 * n + 1
  have himg : ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).image
      (fun ij => (a + d * ij.1) + (a + d * ij.2)) =
      (Finset.range (2 * n + 1)).image (fun k : ℕ => 2 * a + d * k) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
      exact ⟨i + j, by omega, by push_cast; ring⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hkn : k ≤ n
      · exact ⟨k, 0, ⟨by omega, by omega⟩, by push_cast; ring⟩
      · exact ⟨n, k - n, ⟨by omega, by omega⟩, by rw [Nat.cast_sub (by omega)]; ring⟩
  rw [himg, Finset.card_image_of_injective _ ?_, Finset.card_range]
  intro k l hkl
  simp only at hkl
  have : (d : ℤ) * k = d * l := by linarith
  exact_mod_cast mul_left_cancel₀ hd.ne' this
