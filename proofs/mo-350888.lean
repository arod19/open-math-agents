import OMAStatements.S_mo_350888

-- Problem: mo-350888
-- Upstream: formal-conjectures statements/mo-350888.lean (declaration OMA.S_mo_350888.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (rz)^n with |rz| = |z| < 1 and ||r^n|| = 1; geometric series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_350888.main := by
  intro r z hr hz
  have hrz : ‖r * z‖ < 1 := by rw [norm_mul, hr, one_mul]; exact hz
  constructor
  · simp_rw [← mul_pow]
    exact tsum_geometric_of_norm_lt_one hrz
  · simp_rw [norm_pow, hr, one_pow]
    simp only [Complex.ofReal_one, one_mul]
    exact tsum_geometric_of_norm_lt_one hz
