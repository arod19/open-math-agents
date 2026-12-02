import OMAStatements.S_mo_239731

-- Problem: mo-239731
-- Upstream: formal-conjectures statements/mo-239731.lean (declaration OMA.S_mo_239731.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. gcd(2b, c) = gcd(2, c) because b is coprime to c; associativity of gcd.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239731.main := by
  intro a b c hbc
  have key : Nat.gcd (2 * b) c = Nat.gcd 2 c := Nat.Coprime.gcd_mul_right_cancel 2 hbc
  have e : Nat.gcd (Nat.gcd a (2 * b)) c = Nat.gcd a (Nat.gcd 2 c) := by
    rw [Nat.gcd_assoc, key]
  refine ⟨e, fun h => ?_⟩
  rw [e, Nat.Coprime.gcd_eq_one h, Nat.gcd_one_right]
