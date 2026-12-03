import OMAStatements.S_mo_412635

-- Problem: mo-412635
-- Upstream: formal-conjectures statements/mo-412635.lean (declaration OMA.S_mo_412635.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Straight-line path; a function with zero derivative is constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412635.main := by
  refine ⟨fun x y => ⟨fun t => x + t * (y - x), by simp, by simp, fun t => ?_⟩, fun ρ hρ x => ?_⟩
  · simpa using ((hasDerivAt_id' t).mul_const (y - x)).const_add x
  · exact is_const_of_deriv_eq_zero (fun t => (hρ x t).differentiableAt) (fun t => (hρ x t).deriv) 1 0
