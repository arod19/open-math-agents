import OMAStatements.S_mo_310624

-- Problem: mo-310624
-- Upstream: formal-conjectures statements/mo-310624.lean (declaration OMA.S_mo_310624.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. biadditivity (map_add).
-/

theorem OMA.solution : type_of% @OMA.S_mo_310624.main := by
  intro X Y Z _ _ _ B x₁ x₂ y₁ y₂
  simp only [map_add, AddMonoidHom.add_apply]
  abel
