import OMAStatements.S_mo_239063

-- Problem: mo-239063
-- Upstream: formal-conjectures statements/mo-239063.lean (declaration OMA.S_mo_239063.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Leibniz: D(x^p) = p x^(p-1) D x, and p = 0 in A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239063.main := by
  intro p A _ _ D x
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
