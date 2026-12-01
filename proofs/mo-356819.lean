import OMAStatements.S_mo_356819

-- Problem: mo-356819
-- Upstream: formal-conjectures statements/mo-356819.lean (declaration OMA.S_mo_356819.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. induction on k with the four entries of the power.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  have e00 : OMA.S_mo_356819.upper p a b c 0 0 = a := rfl
  have e01 : OMA.S_mo_356819.upper p a b c 0 1 = c := rfl
  have e10 : OMA.S_mo_356819.upper p a b c 1 0 = 0 := rfl
  have e11 : OMA.S_mo_356819.upper p a b c 1 1 = b := rfl
  have key : ∀ k : ℕ, (OMA.S_mo_356819.upper p a b c ^ k) 0 0 = a ^ k ∧
      (OMA.S_mo_356819.upper p a b c ^ k) 1 0 = 0 ∧
      (OMA.S_mo_356819.upper p a b c ^ k) 1 1 = b ^ k ∧
      (a - b) * (OMA.S_mo_356819.upper p a b c ^ k) 0 1 = c * (a ^ k - b ^ k) := by
    intro k
    induction k with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [pow_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, e00, e01, e10, e11]
      refine ⟨by ring, by ring, by ring, by linear_combination b * h4⟩
  exact ⟨(key k).1, (key k).2.2.2⟩
