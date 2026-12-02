import OMAStatements.S_mo_181316

-- Problem: mo-181316
-- Upstream: formal-conjectures statements/mo-181316.lean (declaration OMA.S_mo_181316.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. i^2 = j^2 forces i = j, so the filter is the diagonal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181316.main := by
  intro n
  have h : ((Finset.range n).product (Finset.range n)).filter (fun p => p.1 ^ 2 = p.2 ^ 2) =
      (Finset.range n).image (fun i => (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hij, h⟩
      have hij' := Finset.mem_product.mp hij
      have : i = j := Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h
      exact ⟨i, by simpa using hij'.1, rfl, this⟩
    · rintro ⟨a, ha, rfl, rfl⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr ha⟩, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Finset.card_range]
