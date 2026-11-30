import OMAStatements.S_mo_328337

-- Problem: mo-328337
-- Upstream: formal-conjectures statements/mo-328337.lean (declaration OMA.S_mo_328337.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand the twisted derivation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_328337.main := by
  intro R _ σ a x y
  refine ⟨?_, ?_, ?_⟩ <;> simp only [OMA.S_mo_328337.D, map_add, map_mul, map_one] <;> noncomm_ring
