import OMAStatements.S_mo_21619

-- Problem: mo-21619
-- Upstream: formal-conjectures statements/mo-21619.lean (declaration OMA.S_mo_21619.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sol' = b e^(az) = a sol + b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_21619.main := by
  intro a b ha
  refine ⟨by simp [OMA.S_mo_21619.sol], fun z => ?_⟩
  have h := (((hasDerivAt_id z).const_mul a).cexp.sub_const 1).const_mul (b / a)
  exact h.congr_deriv (by simp only [id, mul_one, OMA.S_mo_21619.sol]; field_simp; ring)
