import OMAStatements.S_mo_382508

-- Problem: mo-382508
-- Upstream: formal-conjectures statements/mo-382508.lean (declaration OMA.S_mo_382508.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. If x or y is the center they are adjacent; otherwise both are adjacent to the center 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_382508.main := by
  intro n x y hxy
  by_cases hx : x = 0
  · left; exact Or.inl ⟨hx, fun hy => hxy (hx.trans hy.symm)⟩
  · by_cases hy : y = 0
    · left; exact Or.inr ⟨hy, hx⟩
    · right; exact ⟨0, Or.inr ⟨rfl, hx⟩, Or.inl ⟨rfl, hy⟩⟩
