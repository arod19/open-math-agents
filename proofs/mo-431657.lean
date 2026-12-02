import OMAStatements.S_mo_431657

-- Problem: mo-431657
-- Upstream: formal-conjectures statements/mo-431657.lean (declaration OMA.S_mo_431657.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. least squares: f(z) - f(B/A) = A (z - B/A)^2 >= 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431657.main := by
  intro n a b ha x y
  have e : ∀ z : ℝ, (∑ i, (b i - a i * z) ^ 2) =
      (∑ i, b i ^ 2) - 2 * z * (∑ i, a i * b i) + z ^ 2 * (∑ i, a i ^ 2) := by
    intro z
    have : ∀ i, (b i - a i * z) ^ 2 = b i ^ 2 - 2 * z * (a i * b i) + z ^ 2 * a i ^ 2 :=
      fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [e, e]
  have hA : (∑ i, a i ^ 2) ≠ 0 := ha.ne'
  have key : ((∑ i, b i ^ 2) - 2 * (x * y) * (∑ i, a i * b i) + (x * y) ^ 2 * (∑ i, a i ^ 2)) -
      ((∑ i, b i ^ 2) - 2 * ((∑ j, a j * b j) / (∑ j, a j ^ 2)) * (∑ i, a i * b i) +
        ((∑ j, a j * b j) / (∑ j, a j ^ 2)) ^ 2 * (∑ i, a i ^ 2)) =
      (∑ i, a i ^ 2) * (x * y - (∑ j, a j * b j) / (∑ j, a j ^ 2)) ^ 2 := by
    field_simp
    ring
  have : 0 ≤ (∑ i, a i ^ 2) * (x * y - (∑ j, a j * b j) / (∑ j, a j ^ 2)) ^ 2 := by positivity
  linarith
