import OMAStatements.S_mo_380588

-- Problem: mo-380588
-- Upstream: formal-conjectures statements/mo-380588.lean (declaration OMA.S_mo_380588.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det of a product and det of the conjugate transpose.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
