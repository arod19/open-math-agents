import OMAStatements.S_mo_233946

-- Problem: mo-233946
-- Upstream: formal-conjectures statements/mo-233946.lean (declaration OMA.S_mo_233946.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the geometric sum of r^j vanishes since r^n = 1 and r != 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233946.main := by
  intro n x c r hr hr1
  have hg : (∑ j ∈ Finset.range n, r ^ j) = 0 := by
    have h := geom_sum_mul r n
    rw [hr, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hr1)
  constructor
  · simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hg, mul_zero, add_zero]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
