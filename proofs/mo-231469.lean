import OMAStatements.S_mo_231469

-- Problem: mo-231469
-- Upstream: formal-conjectures statements/mo-231469.lean (declaration OMA.S_mo_231469.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. h^2 = 1/2 everywhere, so the integral is 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hsq : ∀ x, (OMA.S_mo_231469.h x) ^ 2 = 1 / 2 := by
    intro x
    unfold OMA.S_mo_231469.h
    split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hint : (∫ x in (0 : ℝ)..1, (OMA.S_mo_231469.h x) ^ 2) = 1 / 2 := by
    simp_rw [hsq]
    norm_num
  exact ⟨hint, by rw [hint]; norm_num⟩
