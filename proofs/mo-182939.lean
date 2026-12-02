import OMAStatements.S_mo_182939

-- Problem: mo-182939
-- Upstream: formal-conjectures statements/mo-182939.lean (declaration OMA.S_mo_182939.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. clear denominators (field_simp).
-/

theorem OMA.solution : type_of% @OMA.S_mo_182939.main := by
  intro z₁ z₂ w₁ w₂ h1 h2 h3 h4
  field_simp
