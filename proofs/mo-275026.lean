import OMAStatements.S_mo_275026

-- Problem: mo-275026
-- Upstream: formal-conjectures statements/mo-275026.lean (declaration OMA.S_mo_275026.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integral is (1 - u^2)/2 and 2/3 minus the sum is (3u - 1)^2/6.
-/

theorem OMA.solution : type_of% @OMA.S_mo_275026.main := by
  refine ⟨fun u _ _ => ?_, ?_⟩
  · rw [integral_id]
    nlinarith [sq_nonneg (3 * u - 1)]
  · rw [integral_id]
    norm_num
