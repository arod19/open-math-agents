import OMAStatements.S_mo_205953

-- Problem: mo-205953
-- Upstream: formal-conjectures statements/mo-205953.lean (declaration OMA.S_mo_205953.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. n -> 2 n^3 + 1 is strictly increasing, so injective on range (t + 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_205953.main := by
  intro t
  have hmono : StrictMono (fun n : ℕ => 2 * n ^ 3 + 1) := by
    intro a b hab
    have := Nat.pow_lt_pow_left hab (by norm_num : (3:ℕ) ≠ 0)
    simp only
    omega
  refine ⟨?_, fun n => hmono.le_iff_le⟩
  unfold OMA.S_mo_205953.values
  rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_range]
