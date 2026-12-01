import OMAStatements.S_mo_345156

-- Problem: mo-345156
-- Upstream: formal-conjectures statements/mo-345156.lean (declaration OMA.S_mo_345156.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f = (x^2 + y^2)^2: partial derivatives by HasDerivAt.pow, nonnegativity, zero set and level sets by nlinarith, and the second derivatives at 0 vanish.
-/

theorem OMA.solution : type_of% @OMA.S_mo_345156.main := by
  have hdx : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (t, y)) (4 * x * (x ^ 2 + y ^ 2)) x := by
    intro x y
    exact (((hasDerivAt_pow 2 x).add_const (y ^ 2)).pow 2).congr_deriv
      (by first | (norm_num; ring) | ring | (simp; ring))
  have hdy : ∀ x y : ℝ, HasDerivAt (fun t => OMA.S_mo_345156.f (x, t)) (4 * y * (x ^ 2 + y ^ 2)) y := by
    intro x y
    exact (((hasDerivAt_pow 2 y).const_add (x ^ 2)).pow 2).congr_deriv
      (by first | (norm_num; ring) | ring | (simp; ring))
  refine ⟨by unfold OMA.S_mo_345156.f; fun_prop, fun x y => ⟨hdx x y, hdy x y⟩, fun x y => ⟨?_, ?_, ?_, ?_⟩,
    fun x y => ?_, ?_, ?_⟩
  · show 0 ≤ (x ^ 2 + y ^ 2) ^ 2; positivity
  · show (x ^ 2 + y ^ 2) ^ 2 = 0 ↔ x = 0 ∧ y = 0
    constructor
    · intro h
      have hs : x ^ 2 + y ^ 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp h
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx, (pow_eq_zero_iff two_ne_zero).mp hy⟩
    · rintro ⟨rfl, rfl⟩; norm_num
  · intro h
    show (x ^ 2 + y ^ 2) ^ 2 ≤ 1
    exact pow_le_one₀ (by positivity) h
  · intro h
    show (x ^ 2 + y ^ 2) ^ 2 = 1
    rw [h]; norm_num
  · constructor
    · rintro ⟨h1, h2⟩
      by_cases hs : x ^ 2 + y ^ 2 = 0
      · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
        exact ⟨(pow_eq_zero_iff two_ne_zero).mp hx, (pow_eq_zero_iff two_ne_zero).mp hy⟩
      · constructor
        · rcases mul_eq_zero.mp h1 with h | h
          · linarith
          · exact absurd h hs
        · rcases mul_eq_zero.mp h2 with h | h
          · linarith
          · exact absurd h hs
    · rintro ⟨rfl, rfl⟩; norm_num
  · have d1 : (fun x => deriv (fun t => OMA.S_mo_345156.f (t, 0)) x) = fun x => 4 * x * (x ^ 2 + 0 ^ 2) :=
      funext fun x => (hdx x 0).deriv
    rw [d1]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul ((hasDerivAt_pow 2 (0 : ℝ)).add_const (0 ^ 2))
    exact (h.congr_deriv (by simp)).deriv
  · have d1 : (fun y => deriv (fun t => OMA.S_mo_345156.f (0, t)) y) = fun y => 4 * y * (0 ^ 2 + y ^ 2) :=
      funext fun y => (hdy 0 y).deriv
    rw [d1]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul 4).mul ((hasDerivAt_pow 2 (0 : ℝ)).const_add (0 ^ 2))
    exact (h.congr_deriv (by simp)).deriv
