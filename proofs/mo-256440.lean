import OMAStatements.S_mo_256440

-- Problem: mo-256440
-- Upstream: formal-conjectures statements/mo-256440.lean (declaration OMA.S_mo_256440.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Geometric sum identity in a ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := by
  intro n k A
  exact ⟨geom_sum_mul A (k + 1), mul_geom_sum A (k + 1)⟩
