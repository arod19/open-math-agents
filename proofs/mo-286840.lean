import OMAStatements.S_mo_286840

-- Problem: mo-286840
-- Upstream: formal-conjectures statements/mo-286840.lean (declaration OMA.S_mo_286840.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Combine the real powers of p and 1 - p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286840.main := by
  intro p a₁ a₂ b₁ b₂ hp hp1
  have h1p : 0 < 1 - p := by linarith
  show p ^ (a₁ - 1) * (1 - p) ^ (b₁ - 1) * ((1 - p) ^ (a₂ - 1) * p ^ (b₂ - 1)) =
    p ^ (a₁ + b₂ - 2) * (1 - p) ^ (b₁ + a₂ - 2)
  rw [show a₁ + b₂ - 2 = (a₁ - 1) + (b₂ - 1) by ring, show b₁ + a₂ - 2 = (b₁ - 1) + (a₂ - 1) by ring,
    Real.rpow_add hp, Real.rpow_add h1p]
  ring
