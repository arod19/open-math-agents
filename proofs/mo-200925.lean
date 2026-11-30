import OMAStatements.S_mo_200925

-- Problem: mo-200925
-- Upstream: formal-conjectures statements/mo-200925.lean (declaration OMA.S_mo_200925.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each term is 1/n; n^2 of them.
-/

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [div_pow, Real.sq_sqrt hn'.le, ha]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
