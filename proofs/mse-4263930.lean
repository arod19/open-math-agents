import OMAStatements.S_mse_4263930

-- Problem: mse-4263930
-- Upstream: formal-conjectures statements/mse-4263930.lean (declaration OMA.S_mse_4263930.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. split on which of 2^r and t is smaller; nlinarith with the gap product.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht hm
  have hu : (0 : ℤ) < 2 ^ r := by positivity
  generalize (2 : ℤ) ^ r = u at hu hm ⊢
  rcases le_total u t with h | h
  · rw [min_eq_left h, max_eq_right h] at hm
    rw [min_eq_left h, abs_of_nonpos (by linarith : u - t ≤ 0)]
    obtain ⟨h1, h2⟩ := hm
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ t - 1 - m) (by omega : (0 : ℤ) ≤ m + u)]
  · rw [min_eq_right h, max_eq_left h] at hm
    rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ u - t)]
    obtain ⟨h1, h2⟩ := hm
    nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ u - 1 - m) (by omega : (0 : ℤ) ≤ m + t)]
