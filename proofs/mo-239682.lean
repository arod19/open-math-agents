import OMAStatements.S_mo_239682

-- Problem: mo-239682
-- Upstream: formal-conjectures statements/mo-239682.lean (declaration OMA.S_mo_239682.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. geometric sum: |r^n - 1| <= 2 and |r^s| = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239682.main := by
  intro r s n hr hr1 hn
  have hr1' : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hgeom : ∑ j ∈ Finset.range n, r ^ (s + j) = r ^ s * ((r ^ n - 1) / (r - 1)) := by
    rw [← geom_sum_eq hr1 n, Finset.mul_sum]
    simp_rw [pow_add]
  have hnum : ‖r ^ n - 1‖ ≤ 2 := by
    calc ‖r ^ n - 1‖ ≤ ‖r ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hr]; norm_num
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < ‖r - 1‖ := norm_pos_iff.mpr hr1'
  rw [hgeom, norm_div, norm_mul, norm_pow, hr, one_pow, one_mul, norm_div, Complex.norm_natCast,
    div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ n * ‖r - 1‖)]
