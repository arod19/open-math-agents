import OMAStatements.S_mo_462247

-- Problem: mo-462247
-- Upstream: formal-conjectures statements/mo-462247.lean (declaration OMA.S_mo_462247.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (n+1) C(2n+2, n+1) = 2 (2n+1) C(2n, n), then square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462247.main := by
  intro n
  have h := Nat.succ_mul_centralBinom_succ n
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  refine ⟨h, ?_⟩
  calc (n + 1) ^ 2 * (Nat.choose (2 * (n + 1)) (n + 1)) ^ 2
      = ((n + 1) * Nat.choose (2 * (n + 1)) (n + 1)) ^ 2 := by ring
    _ = (2 * (2 * n + 1) * Nat.choose (2 * n) n) ^ 2 := by rw [h]
    _ = 4 * (2 * n + 1) ^ 2 * (Nat.choose (2 * n) n) ^ 2 := by ring
