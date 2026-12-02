import OMAStatements.S_mo_237784

-- Problem: mo-237784
-- Upstream: formal-conjectures statements/mo-237784.lean (declaration OMA.S_mo_237784.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand (x_i - x_j)^2 and factor the double sums.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237784.main := by
  intro n m x
  have e : ∀ i j, m i * m j * (x i - x j) ^ 2 =
      (m i * x i ^ 2) * m j + m i * (m j * x j ^ 2) - 2 * ((m i * x i) * (m j * x j)) := by
    intro i j; ring
  simp_rw [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring
