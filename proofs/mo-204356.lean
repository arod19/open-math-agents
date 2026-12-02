import OMAStatements.S_mo_204356

-- Problem: mo-204356
-- Upstream: formal-conjectures statements/mo-204356.lean (declaration OMA.S_mo_204356.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p = 2C+1: the progression has <= 3 points in [-N,N], and 3C < 2N+1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204356.main := by
  intro C
  refine ⟨2 * C + 1, by omega, fun N hN => ⟨?_, ?_⟩⟩
  · intro x hx
    simp only [OMA.S_mo_204356.progression, Finset.mem_image, Finset.mem_Icc] at hx
    obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := hx
    have hN' : ((2 * C + 1 : ℕ) : ℤ) ≤ N := by exact_mod_cast hN
    rw [Finset.mem_Icc]
    push_cast at hN' ⊢
    have hp : (0 : ℤ) ≤ 2 * C + 1 := by positivity
    constructor <;> nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ z + 1) hp,
      mul_nonneg (by linarith : (0 : ℤ) ≤ 1 - z) hp]
  · have h3 : (OMA.S_mo_204356.progression (2 * C + 1)).card ≤ 3 :=
      Finset.card_image_le.trans (by rw [Int.card_Icc]; rfl)
    have h4 := Nat.mul_le_mul_left C h3
    rw [Int.card_Icc]
    omega
