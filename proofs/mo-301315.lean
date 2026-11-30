import OMAStatements.S_mo_301315

-- Problem: mo-301315
-- Upstream: formal-conjectures statements/mo-301315.lean (declaration OMA.S_mo_301315.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Divisors 1, 3, 9 give Jacobi symbols 1, -1, 1; one prime factor; 2 is not a square mod 9.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, by decide⟩
  have hd : Nat.divisors 9 = {1, 3, 9} := by decide
  have hp : (9 : ℕ).primeFactors = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  unfold OMA.S_mo_301315.psi
  rw [hd, hp]
  norm_num [Finset.sum_insert]
