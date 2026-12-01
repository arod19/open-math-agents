import OMAStatements.S_mo_322648

-- Problem: mo-322648
-- Upstream: formal-conjectures statements/mo-322648.lean (declaration OMA.S_mo_322648.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sin is smooth and 2 pi periodic; sin(-pi/2) = -1, not 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_322648.main := by
  refine ⟨Real.contDiff_sin, Real.sin_periodic, ?_⟩
  rw [Real.sin_neg, Real.sin_pi_div_two]
  norm_num
