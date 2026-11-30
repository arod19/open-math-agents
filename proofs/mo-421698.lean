import OMAStatements.S_mo_421698

-- Problem: mo-421698
-- Upstream: formal-conjectures statements/mo-421698.lean (declaration OMA.S_mo_421698.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand; the differences are multiples of 3, which is 0 in ZMod 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421698.main := by
  have h3 : (3 : Polynomial (ZMod 3)) = 0 := by
    rw [(map_ofNat Polynomial.C 3).symm,
      show (3 : ZMod 3) = 0 from rfl, map_zero]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-Polynomial.X) * h3
  · linear_combination (1 - Polynomial.X) * h3
