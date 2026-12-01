import OMAStatements.S_mo_266152

-- Problem: mo-266152
-- Upstream: formal-conjectures statements/mo-266152.lean (declaration OMA.S_mo_266152.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Both a and b are less than sqrt (a^2 + b^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have h1 : b < Real.sqrt (a ^ 2 + b ^ 2) := (Real.lt_sqrt hb.le).mpr (by nlinarith)
  have h2 : a < Real.sqrt (a ^ 2 + b ^ 2) := (Real.lt_sqrt ha.le).mpr (by nlinarith)
  constructor <;> linarith
