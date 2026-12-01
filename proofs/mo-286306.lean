import OMAStatements.S_mo_286306

-- Problem: mo-286306
-- Upstream: formal-conjectures statements/mo-286306.lean (declaration OMA.S_mo_286306.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Apply the chain condition and torsion-freeness (r smul is injective) to the two boundary equations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286306.main := by
  intro R A B C _ _ _ _ _ _ _ _ _ _ d₁ d₀ r hr chain c c' u b b' h h' hc
  constructor
  · have h0 : r • d₀ b = 0 := by rw [← map_smul, ← h, chain]
    rcases smul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hr
    · exact h1
  · apply smul_right_injective B hr
    show r • b' = r • (b + d₁ u)
    rw [← h', hc, map_add, map_smul, h, smul_add]
