import OMAStatements.S_mo_157536

-- Problem: mo-157536
-- Upstream: formal-conjectures statements/mo-157536.lean (declaration OMA.S_mo_157536.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Submodules are closed under the line; derivative of x + s v.
-/

theorem OMA.solution : type_of% @OMA.S_mo_157536.main := by
  intro E I _ _ W x v hx hv
  refine ⟨fun t i => (W i).add_mem (hx i) ((W i).smul_mem t (hv i)), fun t => ?_⟩
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x
