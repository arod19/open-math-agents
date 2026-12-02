import OMAStatements.S_mo_417118

-- Problem: mo-417118
-- Upstream: formal-conjectures statements/mo-417118.lean (declaration OMA.S_mo_417118.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 1.09544 < sqrt(6/5) < 1.0955, then square both bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417118.main := by
  have l1 : (109544 : ℝ) / 100000 < Real.sqrt (6 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have u1 : Real.sqrt (6 / 5) < (10955 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith
