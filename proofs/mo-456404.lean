import OMAStatements.S_mo_456404

-- Problem: mo-456404
-- Upstream: formal-conjectures statements/mo-456404.lean (declaration OMA.S_mo_456404.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The pairing and the reflection identities expand by ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]; ring
  · simp [OMA.S_mo_456404.reflect]
  · dsimp only
    refine ⟨?_, ?_, ?_⟩ <;> simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect] <;> ring
