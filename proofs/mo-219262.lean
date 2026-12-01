import OMAStatements.S_mo_219262

-- Problem: mo-219262
-- Upstream: formal-conjectures statements/mo-219262.lean (declaration OMA.S_mo_219262.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Geometric sum of w = zeta^d with w^N = 1 and w ne 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219262.main := by
  intro N d ζ hN hd
  have e : ∀ k, ζ ^ (d * k) = (ζ ^ d) ^ k := fun k => pow_mul ζ d k
  simp_rw [e]
  have h1 : (ζ ^ d) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hN, one_pow]
  rw [geom_sum_eq hd, h1, sub_self, zero_div]
