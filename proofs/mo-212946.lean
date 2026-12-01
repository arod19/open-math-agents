import OMAStatements.S_mo_212946

-- Problem: mo-212946
-- Upstream: formal-conjectures statements/mo-212946.lean (declaration OMA.S_mo_212946.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Integral of a constant; 2 pi is not 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212946.main := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_const]
    first | simp | (simp; ring) | (push_cast; ring)
  · rw [Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
    intro h
    nlinarith [Real.pi_gt_three]
