import OMAStatements.S_mo_204702

-- Problem: mo-204702
-- Upstream: formal-conjectures statements/mo-204702.lean (declaration OMA.S_mo_204702.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Every term is exp 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_204702.main := by
  intro α _ f p h
  simp [h]
