import OMAStatements.S_mo_123038

-- Problem: mo-123038
-- Upstream: formal-conjectures statements/mo-123038.lean (declaration OMA.S_mo_123038.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The numerator is 1 - x^2 - y^2; clear denominators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have hD : 1 - x ^ 2 - y ^ 2 ≠ 0 := by intro h0; linarith
  have hD' : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) ≠ 0 := by
    have : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
    have : 0 ≤ (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) := by positivity
    linarith
  rw [div_eq_one_iff_eq (pow_ne_zero 2 hD')]
  first | (field_simp; ring) | field_simp
