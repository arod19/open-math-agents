import OMAStatements.S_mo_461849

-- Problem: mo-461849
-- Upstream: formal-conjectures statements/mo-461849.lean (declaration OMA.S_mo_461849.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 3481 = 59^2, phi(59^2) = 59 * 58 = 3422, and 3423 = 3 * 1141.
-/

theorem OMA.solution : type_of% @OMA.S_mo_461849.main := by
  have hp : Nat.Prime 59 := by norm_num
  refine ⟨by norm_num, hp, ?_, by norm_num⟩
  rw [show (5101 : ℕ) - 1620 = 59 ^ 2 by norm_num, Nat.totient_prime_pow hp (by norm_num)]
  norm_num
