import OMAStatements.S_mo_411862

-- Problem: mo-411862
-- Upstream: formal-conjectures statements/mo-411862.lean (declaration OMA.S_mo_411862.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Noncommutative ring normalization.
-/

theorem OMA.solution : type_of% @OMA.S_mo_411862.main := by
  intro R _ x₁ x₂ x₃ t
  noncomm_ring
