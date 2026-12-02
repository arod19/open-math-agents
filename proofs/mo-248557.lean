import OMAStatements.S_mo_248557

-- Problem: mo-248557
-- Upstream: formal-conjectures statements/mo-248557.lean (declaration OMA.S_mo_248557.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. triangle inequality and min a b <= a, b; equality at (p,q) if a <= b, else at (p,p).
-/

theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  refine ⟨fun x y => ?_, ?_⟩
  · have htri : dist p q ≤ dist x p + dist x y + dist y q := by
      have := dist_triangle4 p x y q
      rw [dist_comm p x] at this
      linarith
    have hm : 0 ≤ min a b := le_min ha hb
    have h1 := mul_le_mul_of_nonneg_left htri hm
    nlinarith [min_le_left a b, min_le_right a b, dist_nonneg (x := x) (y := p),
      dist_nonneg (x := x) (y := y), dist_nonneg (x := y) (y := q),
      mul_le_mul_of_nonneg_right (min_le_left a b) (dist_nonneg (x := x) (y := y)),
      mul_le_mul_of_nonneg_right (min_le_right a b) (dist_nonneg (x := x) (y := p)),
      mul_le_mul_of_nonneg_right (min_le_right a b) (dist_nonneg (x := y) (y := q))]
  · rcases le_total a b with h | h
    · refine ⟨p, q, ?_⟩
      rw [min_eq_left h]; simp
    · refine ⟨p, p, ?_⟩
      rw [min_eq_right h]; simp
