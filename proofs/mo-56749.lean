import OMAStatements.S_mo_56749

-- Problem: mo-56749
-- Upstream: formal-conjectures statements/mo-56749.lean (declaration OMA.S_mo_56749.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a = min t m, b = t - a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    omega
  · intro h
    exact ⟨min t m, t - min t m, min_le_right _ _, by omega, by omega⟩
