import OMAStatements.S_mo_231062

-- Problem: mo-231062
-- Upstream: formal-conjectures statements/mo-231062.lean (declaration OMA.S_mo_231062.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. both sides are equivalent to b^2 <= 2 a^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231062.main := by
  intro a b ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ ha, div_le_div_iff₀ hs hb, one_mul]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul'' hc hc (by positivity) (by positivity)]
  · intro h
    nlinarith [mul_le_mul h h (by positivity) (by positivity)]
