import OMAStatements.S_mo_376349

-- Problem: mo-376349
-- Upstream: formal-conjectures statements/mo-376349.lean (declaration OMA.S_mo_376349.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (p)^2 + (q)^2 = (p - q)^2/2 + (p + q)^2/2 and |u - v| <= r <= g1 - g2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376349.main := by
  intro g₁ g₂ r hr hg
  dsimp only
  refine ⟨le_of_eq (by ring), fun u v huv => ?_⟩
  have h1 : u - v ≤ r := by nlinarith
  nlinarith [sq_nonneg (g₁ - u + (g₂ - v)),
    mul_nonneg (show (0:ℝ) ≤ r - (u - v) by linarith) (show (0:ℝ) ≤ 2 * (g₁ - g₂) - (u - v) - r by linarith)]
