import OMAStatements.S_mo_412588

-- Problem: mo-412588
-- Upstream: formal-conjectures statements/mo-412588.lean (declaration OMA.S_mo_412588.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take x = u; conversely x <= u < 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412588.main := by
  intro l u hlu
  constructor
  · intro h
    exact h u hlu le_rfl
  · intro hu x _ hx
    linarith
