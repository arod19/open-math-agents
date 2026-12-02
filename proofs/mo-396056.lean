import OMAStatements.S_mo_396056

-- Problem: mo-396056
-- Upstream: formal-conjectures statements/mo-396056.lean (declaration OMA.S_mo_396056.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. take eps/2; for x != 0 the derivative of |y| is sign x, which is nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396056.main := by
  intro ε hε
  refine ⟨ε / 2, by linarith, by linarith, fun x h1 _ => ?_⟩
  have hx : x ≠ 0 := by
    intro h
    rw [h, abs_zero] at h1
    linarith
  rw [(hasDerivAt_abs hx).deriv]
  rcases hx.lt_or_gt with h | h
  · rw [sign_neg h]; norm_num
  · rw [sign_pos h]; norm_num
