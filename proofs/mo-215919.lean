import OMAStatements.S_mo_215919

-- Problem: mo-215919
-- Upstream: formal-conjectures statements/mo-215919.lean (declaration OMA.S_mo_215919.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check of a! mod 5 for a < 5.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215919.main := by
  exact ⟨by norm_num, by decide⟩
