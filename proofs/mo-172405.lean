import OMAStatements.S_mo_172405

-- Problem: mo-172405
-- Upstream: formal-conjectures statements/mo-172405.lean (declaration OMA.S_mo_172405.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = (x x^-1) x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A x hx
  have h := Set.mul_mem_mul (Set.mul_mem_mul hx (Set.inv_mem_inv.mpr hx)) hx
  rwa [mul_inv_cancel, one_mul] at h
