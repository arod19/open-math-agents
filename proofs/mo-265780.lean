import OMAStatements.S_mo_265780

-- Problem: mo-265780
-- Upstream: formal-conjectures statements/mo-265780.lean (declaration OMA.S_mo_265780.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. divisorsAntidiagonal is the image of divisors under d -> (d, n/d) (Nat.map_div_right_divisors).
-/

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n _
  rw [← Nat.map_div_right_divisors, Finset.card_map]
