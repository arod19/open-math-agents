import OMAStatements.S_mo_227986

-- Problem: mo-227986
-- Upstream: formal-conjectures statements/mo-227986.lean (declaration OMA.S_mo_227986.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. t = |C| + 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227986.main := by
  intro C
  refine ⟨|C| + 1, by positivity, ?_⟩
  rw [div_lt_one (by positivity)]
  linarith [le_abs_self C]
