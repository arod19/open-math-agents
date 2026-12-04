import OMAStatements.S_mo_83482

-- Problem: mo-83482
-- Upstream: formal-conjectures statements/mo-83482.lean (declaration OMA.S_mo_83482.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. evaluate the ifs; z t true = 1 for t = delta/2 > 0 while z 0 true = 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht h => ?_, fun z h0 hpos δ hδ => ⟨δ / 2, by positivity, by linarith, ?_⟩⟩
  · simp at h; linarith
  · rw [hpos _ (by positivity), h0]
    norm_num
