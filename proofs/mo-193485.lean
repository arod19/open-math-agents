import OMAStatements.S_mo_193485

-- Problem: mo-193485
-- Upstream: formal-conjectures statements/mo-193485.lean (declaration OMA.S_mo_193485.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. both inequalities force 1 < 2r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  refine ⟨fun c r hr h => ?_, fun r hr => ⟨0, 1, by simpa using hr, by simpa using hr⟩⟩
  obtain ⟨h0, h1⟩ := h
  obtain ⟨a1, a2⟩ := abs_lt.mp h0
  obtain ⟨b1, b2⟩ := abs_lt.mp h1
  linarith
