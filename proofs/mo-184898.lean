import OMAStatements.S_mo_184898

-- Problem: mo-184898
-- Upstream: formal-conjectures statements/mo-184898.lean (declaration OMA.S_mo_184898.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a x + b = 0 iff b = a (-x).
-/

theorem OMA.solution : type_of% @OMA.S_mo_184898.main := by
  intro a b
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨-x, by linear_combination hx⟩
  · rintro ⟨c, rfl⟩
    exact ⟨-c, by ring⟩
