import OMAStatements.S_mo_210619

-- Problem: mo-210619
-- Upstream: formal-conjectures statements/mo-210619.lean (declaration OMA.S_mo_210619.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. parametrize by t = z.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210619.main := by
  intro x y z
  constructor
  · rintro ⟨hx, hy, hz, h1, h2⟩
    exact ⟨z, hz, by linarith, by linarith, by linarith, rfl⟩
  · rintro ⟨t, ht0, ht1, rfl, rfl, rfl⟩
    exact ⟨by linarith, by linarith, ht0, by ring, by ring⟩
