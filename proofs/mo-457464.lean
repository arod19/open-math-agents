import OMAStatements.S_mo_457464

-- Problem: mo-457464
-- Upstream: formal-conjectures statements/mo-457464.lean (declaration OMA.S_mo_457464.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x (y + B z) = x y + B (x z) with x y < B.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457464.main := by
  intro x y z B hB hxy
  have e : x * (y + B * z) = x * y + B * (x * z) := by ring
  rw [e]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy]
  · rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hxy, zero_add]
