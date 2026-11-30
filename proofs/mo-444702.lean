import OMAStatements.S_mo_444702

-- Problem: mo-444702
-- Upstream: formal-conjectures statements/mo-444702.lean (declaration OMA.S_mo_444702.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. A countable union is null iff each set is.
-/

theorem OMA.solution : type_of% @OMA.S_mo_444702.main := by
  intro X _ μ S
  exact MeasureTheory.measure_iUnion_null_iff.symm
