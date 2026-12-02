import OMAStatements.S_mo_439218

-- Problem: mo-439218
-- Upstream: formal-conjectures statements/mo-439218.lean (declaration OMA.S_mo_439218.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cos(2u) = 2 cos(u)^2 - 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439218.main := by
  intro c₀ c₁ c₂ a ω t
  rw [Real.cos_two_mul]
  ring
