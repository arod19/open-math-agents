import OMAStatements.S_mo_96544

-- Problem: mo-96544
-- Upstream: formal-conjectures statements/mo-96544.lean (declaration OMA.S_mo_96544.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |difference of means| <= e n, then squeeze.
-/

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  apply squeeze_zero_norm _ he
  intro n
  have hn : (0 : ℝ) < n + 1 := by positivity
  rw [Real.norm_eq_abs, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ t ∈ Finset.range (n + 1), (x t n - y t)| ≤ ∑ t ∈ Finset.range (n + 1), |x t n - y t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (n + 1), e n := Finset.sum_le_sum fun t ht => hb n t (Finset.mem_range.mp ht)
    _ = e n * (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
