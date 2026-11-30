import OMAStatements.S_mo_219488

-- Problem: mo-219488
-- Upstream: formal-conjectures statements/mo-219488.lean (declaration OMA.S_mo_219488.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand the 2x2 products entrywise; ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply]
  simp [OMA.S_mo_219488.symmetricMatrix, OMA.S_mo_219488.ones]
  ring
