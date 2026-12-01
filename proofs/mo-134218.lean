import OMAStatements.S_mo_134218

-- Problem: mo-134218
-- Upstream: formal-conjectures statements/mo-134218.lean (declaration OMA.S_mo_134218.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp |x| >= 1; abs is continuous and not differentiable at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨fun x => ?_, continuous_abs, not_differentiableAt_abs_zero⟩
  rw [abs_abs]
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  nlinarith [abs_nonneg x]
