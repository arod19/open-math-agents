import OMAStatements.S_mo_75039

-- Problem: mo-75039
-- Upstream: formal-conjectures statements/mo-75039.lean (declaration OMA.S_mo_75039.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check over i, k in 1..6; i = 4, k = 5 attains 9.
-/

theorem OMA.solution : type_of% @OMA.S_mo_75039.main := by
  refine ⟨fun i k h1 h2 h3 h4 h => ?_, ⟨4, 5, by norm_num⟩⟩
  interval_cases i <;> interval_cases k <;> omega
