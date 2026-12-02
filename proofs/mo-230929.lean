import OMAStatements.S_mo_230929

-- Problem: mo-230929
-- Upstream: formal-conjectures statements/mo-230929.lean (declaration OMA.S_mo_230929.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand derivatives of products with X and simplify.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_230929.main := by
  intro R _ f
  simp only [derivative_mul, derivative_X, one_mul, derivative_add]
  ring
