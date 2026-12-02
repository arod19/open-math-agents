import OMAStatements.S_mo_234651

-- Problem: mo-234651
-- Upstream: formal-conjectures statements/mo-234651.lean (declaration OMA.S_mo_234651.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the quartic is homogeneous of degree 4 and the denominator scales by k^4.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234651.main := by
  intro a b c d e p q r s x y k hk hD
  unfold OMA.S_mo_234651.quartic
  have e1 : (k * p) * (k * s) - (k * q) * (k * r) = k ^ 2 * (p * s - q * r) := by ring
  have h1 : ((k * p) * (k * s) - (k * q) * (k * r)) ^ 2 ≠ 0 := by
    rw [e1]; exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hk) hD)
  rw [div_eq_div_iff h1 (pow_ne_zero _ hD), e1]
  ring
