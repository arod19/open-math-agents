import OMAStatements.S_mo_269021

-- Problem: mo-269021
-- Upstream: formal-conjectures statements/mo-269021.lean (declaration OMA.S_mo_269021.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The rotation by (3, 4)/5 is orthogonal; evaluate at (5k, 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_269021.main := by
  refine ⟨fun x y => by simp only [OMA.S_mo_269021.rot]; ring, fun k hk => ⟨?_, by ring, ?_⟩⟩
  · simp only [OMA.S_mo_269021.rot]
    ext <;> ring
  · intro h
    have h2 := congrArg Prod.snd h
    simp at h2
    omega
