import OMAStatements.S_mo_421235

-- Problem: mo-421235
-- Upstream: formal-conjectures statements/mo-421235.lean (declaration OMA.S_mo_421235.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Evaluate the four sample values (Fin.val of literals by rfl) and sum with Fin.sum_univ_four; the constant n+1 terms cancel by mul_div_cancel_left.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have e0 : OMA.S_mo_421235.sample 0 = 1 := by simp [OMA.S_mo_421235.sample]
  have e1 : OMA.S_mo_421235.sample 1 = -1 := by simp [OMA.S_mo_421235.sample]
  have e2 : OMA.S_mo_421235.sample 2 = 0 := by
    unfold OMA.S_mo_421235.sample; rw [v2]; norm_num
  have e3 : OMA.S_mo_421235.sample 3 = 0 := by
    unfold OMA.S_mo_421235.sample; rw [v3]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, e3]; norm_num
  · rw [Fin.sum_univ_four, e0, e1, e2, e3]; norm_num
  · intro n w
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel_left₀ _ hn]
    fin_cases w <;> norm_num [OMA.S_mo_421235.sample]
