import OMAStatements.S_mo_214871

-- Problem: mo-214871
-- Upstream: formal-conjectures statements/mo-214871.lean (declaration OMA.S_mo_214871.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. case split on sign of dot product for upper bound; explicit check for (1,0),(0,1)
-/

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  constructor
  · intro x₁ x₂ y₁ y₂ hx hy
    by_cases h : x₁ * y₁ + x₂ * y₂ ≤ 0
    · left; nlinarith
    · right; nlinarith
  · intro m hm h
    rcases h with h | h <;> linarith
