import OMAStatements.S_mo_275736

-- Problem: mo-275736
-- Upstream: formal-conjectures statements/mo-275736.lean (declaration OMA.S_mo_275736.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the ideal (X, X^2) = (X - 0), quotient by it is Q (evaluation at 0); 2X lies in it.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_275736.main := by
  have hI : OMA.S_mo_275736.I = Ideal.span {X - C (0 : ℚ)} := by
    rw [map_zero, sub_zero]
    unfold OMA.S_mo_275736.I
    apply le_antisymm
    · rw [Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact Ideal.subset_span rfl
      · rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · exact Ideal.span_mono (by simp)
  refine ⟨⟨(Ideal.quotientEquivAlgOfEq ℚ hI).trans (Polynomial.quotientSpanXSubCAlgEquiv 0)⟩, ?_⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, derivative_X_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
