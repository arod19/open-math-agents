import OMAStatements.S_mo_212623

-- Problem: mo-212623
-- Upstream: formal-conjectures statements/mo-212623.lean (declaration OMA.S_mo_212623.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite list facts decided; the multiset equality is a decidable permutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_212623.main := by
  refine ⟨by decide, by decide, Multiset.coe_eq_coe.mpr (by decide), by decide, by decide, by decide, by decide,
    by decide⟩
