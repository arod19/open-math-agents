import OMAStatements.S_mo_455721

-- Problem: mo-455721
-- Upstream: formal-conjectures statements/mo-455721.lean (declaration OMA.S_mo_455721.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The ball of radius one has 5 explicit elements; each generator multiplied by its inverse gives the identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_455721.main := by
  have hcard : OMA.S_mo_455721.ballOne.card = 5 := by
    first
      | decide +kernel
      | (simp [OMA.S_mo_455721.ballOne, OMA.S_mo_455721.generators, OMA.S_mo_455721.inverse]; decide)
      | (norm_num [OMA.S_mo_455721.ballOne, OMA.S_mo_455721.generators, OMA.S_mo_455721.inverse])
  refine ⟨fun s hs => ?_, hcard, by rw [hcard]; norm_num⟩
  simp only [OMA.S_mo_455721.generators, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> norm_num [OMA.S_mo_455721.mul, OMA.S_mo_455721.inverse]
