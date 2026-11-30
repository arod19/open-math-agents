import OMAStatements.S_mse_3089560

-- Problem: mse-3089560
-- Upstream: formal-conjectures statements/mse-3089560.lean (declaration OMA.S_mse_3089560.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. omega after splitting on the parity of i.
-/

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨fun i hi => ?_, fun i j hi hj h => ?_, fun v hv => ?_, fun i hi => ?_⟩
  · unfold OMA.S_mse_3089560.label
    split_ifs <;> omega
  · unfold OMA.S_mse_3089560.label at h
    split_ifs at h <;> omega
  · by_cases h : 2 * v ≤ n
    · exact ⟨2 * v, by omega, by unfold OMA.S_mse_3089560.label; split_ifs <;> omega⟩
    · exact ⟨2 * (n - v) + 1, by omega, by unfold OMA.S_mse_3089560.label; split_ifs <;> omega⟩
  · unfold OMA.S_mse_3089560.label
    split_ifs <;> omega
