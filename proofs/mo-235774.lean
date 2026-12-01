import OMAStatements.S_mo_235774

-- Problem: mo-235774
-- Upstream: formal-conjectures statements/mo-235774.lean (declaration OMA.S_mo_235774.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivatives of x and 2x by simp; the squared gradients 1 and 4 differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  intro x y
  simp [OMA.S_mo_235774.I, OMA.S_mo_235774.J] <;> norm_num
