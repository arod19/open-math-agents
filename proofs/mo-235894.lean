import OMAStatements.S_mo_235894

-- Problem: mo-235894
-- Upstream: formal-conjectures statements/mo-235894.lean (declaration OMA.S_mo_235894.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. T_k(cos t) = cos(k t) termwise.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235894.main := by
  intro n a θ
  rw [Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
  simp
