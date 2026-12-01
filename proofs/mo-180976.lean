import OMAStatements.S_mo_180976

-- Problem: mo-180976
-- Upstream: formal-conjectures statements/mo-180976.lean (declaration OMA.S_mo_180976.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det_fin_two_of; decide over the 8 vectors.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180976.main := by
  refine ⟨fun a b c => by rw [Matrix.det_fin_two_of]; ring, by decide, by decide, by decide, by decide⟩
