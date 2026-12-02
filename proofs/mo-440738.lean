import OMAStatements.S_mo_440738

-- Problem: mo-440738
-- Upstream: formal-conjectures statements/mo-440738.lean (declaration OMA.S_mo_440738.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. phi(14) = 6 and phi(79) = 78; the rest is a numeric check.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440738.main := by
  have h1 : Nat.totient (2 ^ 4 - 2) = 6 := by
    rw [show 2 ^ 4 - 2 = 2 * 7 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  have h2 : Nat.totient (3 ^ 4 - 2) = 78 := by
    rw [show 3 ^ 4 - 2 = 79 by norm_num, Nat.totient_prime (by norm_num)]
  dsimp only
  rw [h1, h2]
  norm_num
