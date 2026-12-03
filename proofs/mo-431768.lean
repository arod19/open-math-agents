import OMAStatements.S_mo_431768

-- Problem: mo-431768
-- Upstream: formal-conjectures statements/mo-431768.lean (declaration OMA.S_mo_431768.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. <x,y> <= |x||y| = 1 and M >= 0; <u,u> = |u|^2 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_431768.main := by
  intro E _ _ m n M hM
  refine ⟨fun x y hx hy => ?_, fun u hu => ?_, by simp⟩
  · apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have := real_inner_le_norm (x i) (y j)
    rw [hx, hy, mul_one] at this
    nlinarith [mul_le_mul_of_nonneg_left this (hM i j)]
  · simp [real_inner_self_eq_norm_sq, hu]
