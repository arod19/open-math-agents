import OMAStatements.S_mo_311206

-- Problem: mo-311206
-- Upstream: formal-conjectures statements/mo-311206.lean (declaration OMA.S_mo_311206.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. p = (prod over S of (X - x))^2: degree 2|S|, and p and p' vanish on S.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311206.main := by
  intro K _ S
  refine ⟨(∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ^ 2, ?_, ?_, ?_⟩
  · exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun x _ => Polynomial.X_sub_C_ne_zero x)
  · calc ((∏ x ∈ S, (Polynomial.X - Polynomial.C x)) ^ 2).natDegree
          ≤ 2 * (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ 2 * S.card := by
          gcongr
          calc (∏ x ∈ S, (Polynomial.X - Polynomial.C x)).natDegree
              ≤ ∑ x ∈ S, (Polynomial.X - Polynomial.C x).natDegree := Polynomial.natDegree_prod_le _ _
            _ = S.card := by simp
  · intro x hx
    have hq : (∏ y ∈ S, (Polynomial.X - Polynomial.C y)).eval x = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    refine ⟨by simp [Polynomial.eval_pow, hq], ?_⟩
    rw [Polynomial.derivative_pow]
    simp [hq]
