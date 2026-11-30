import OMAStatements.S_mo_412914

-- Problem: mo-412914
-- Upstream: formal-conjectures statements/mo-412914.lean (declaration OMA.S_mo_412914.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. c - x_k minus its mean is minus (x_k minus its mean).
-/

theorem OMA.solution : type_of% @OMA.S_mo_412914.main := by
  intro n hn x c
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : ∑ j, (c - x j) = n * c - ∑ j, x j := by simp [Finset.sum_sub_distrib]
  have key : (∑ k, (x k - (∑ j, x j) / n) * ((c - x k) - (∑ j, (c - x j)) / n)) =
      -(∑ k, (x k - (∑ j, x j) / n) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hsum]
    field_simp
    ring
  refine ⟨by rw [key, neg_div], ?_⟩
  rw [key, neg_div, neg_nonpos]
  positivity
