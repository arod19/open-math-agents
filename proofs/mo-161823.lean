import OMAStatements.S_mo_161823

-- Problem: mo-161823
-- Upstream: formal-conjectures statements/mo-161823.lean (declaration OMA.S_mo_161823.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. clear the denominator a; the constraint a r - b q + c p = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_161823.main := by
  intro a b c p q r ha h
  refine ⟨by field_simp, by field_simp, ?_⟩
  field_simp
  linarith
