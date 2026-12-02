import OMAStatements.S_mo_239649

-- Problem: mo-239649
-- Upstream: formal-conjectures statements/mo-239649.lean (declaration OMA.S_mo_239649.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f/g - z = (f - zg)/g and 1 + |f/g|^2 = (|f|^2 + |g|^2)/|g|^2; clear denominators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239649.main := by
  intro f g z hg
  have hn : Complex.normSq g ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  have e1 : f / g - z = (f - z * g) / g := by field_simp
  have e2 : 1 + Complex.normSq (f / g) = (Complex.normSq f + Complex.normSq g) / Complex.normSq g := by
    rw [Complex.normSq_div]; field_simp; ring
  rw [e1, Complex.normSq_div, e2]
  have hz : 0 < 1 + Complex.normSq z := add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)
  by_cases hs : Complex.normSq f + Complex.normSq g = 0
  · rw [hs]; simp
  · field_simp
