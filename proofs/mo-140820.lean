import OMAStatements.S_mo_140820

-- Problem: mo-140820
-- Upstream: formal-conjectures statements/mo-140820.lean (declaration OMA.S_mo_140820.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Woodbury identity with C = 1 (Sherman-Morrison).
-/

theorem OMA.solution : type_of% @OMA.S_mo_140820.main := by
  intro n A U hA hU
  have h := Matrix.add_mul_mul_inv_eq_sub A U 1 U.transpose hA isUnit_one (by rwa [inv_one])
  rwa [inv_one, Matrix.mul_one] at h
