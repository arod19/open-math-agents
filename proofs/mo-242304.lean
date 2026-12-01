import OMAStatements.S_mo_242304

-- Problem: mo-242304
-- Upstream: formal-conjectures statements/mo-242304.lean (declaration OMA.S_mo_242304.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Fintype.card_le_of_injective on rows and on columns.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242304.main := by
  intro m n M h1 h2
  constructor
  · have := Fintype.card_le_of_injective M h1
    simpa using this
  · have := Fintype.card_le_of_injective _ h2
    simpa using this
