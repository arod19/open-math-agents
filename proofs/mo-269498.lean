import OMAStatements.S_mo_269498

-- Problem: mo-269498
-- Upstream: formal-conjectures statements/mo-269498.lean (declaration OMA.S_mo_269498.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det_one, trace_one, orderOf_one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269498.main := by
  refine ⟨Matrix.det_one, ?_, fun n => orderOf_one⟩
  simp [Matrix.trace_one]
