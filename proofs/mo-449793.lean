import OMAStatements.S_mo_449793

-- Problem: mo-449793
-- Upstream: formal-conjectures statements/mo-449793.lean (declaration OMA.S_mo_449793.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand over the 4 functions Fin 2 -> Bool.
-/

theorem OMA.solution : type_of% @OMA.S_mo_449793.main := by
  constructor <;>
  · rw [← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Fintype.sum_bool, finTwoArrowEquiv]
    norm_num
