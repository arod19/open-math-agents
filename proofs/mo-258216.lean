import OMAStatements.S_mo_258216

-- Problem: mo-258216
-- Upstream: formal-conjectures statements/mo-258216.lean (declaration OMA.S_mo_258216.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. empty sum, and the integral of 1 against a probability measure.
-/

theorem OMA.solution : type_of% @OMA.S_mo_258216.main := by
  intro f μ _
  exact ⟨by simp, by simp⟩
