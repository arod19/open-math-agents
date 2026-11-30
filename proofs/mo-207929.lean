import OMAStatements.S_mo_207929

-- Problem: mo-207929
-- Upstream: formal-conjectures statements/mo-207929.lean (declaration OMA.S_mo_207929.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Finite check over ZMod 5; |1/3 - 1| = 2/3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_207929.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [abs_of_neg (by norm_num)]
  norm_num
