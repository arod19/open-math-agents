import OMAStatements.S_mo_212236

-- Problem: mo-212236
-- Upstream: formal-conjectures statements/mo-212236.lean (declaration OMA.S_mo_212236.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f 0 = 0 by homogeneity; concavity at x and -x gives f x + f (-x) <= 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212236.main := by
  intro E _ _ f hc hn hh x
  have h0 : f 0 = 0 := by simpa using hh 0 le_rfl x
  have hcx := hc.2 (Set.mem_univ x) (Set.mem_univ (-x)) (by norm_num : (0:ℝ) ≤ 1 / 2)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 := by rw [smul_neg, add_neg_cancel]
  rw [e, h0, smul_eq_mul, smul_eq_mul] at hcx
  have := hn x
  have := hn (-x)
  linarith
