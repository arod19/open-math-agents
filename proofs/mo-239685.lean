import OMAStatements.S_mo_239685

-- Problem: mo-239685
-- Upstream: formal-conjectures statements/mo-239685.lean (declaration OMA.S_mo_239685.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. h^2 * (Jacobi sum of beta) = Jacobi sum of commutators = 0; cancel h twice.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hnz hβ x y z
  have e : ∀ a b c, h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ, mul_sub, ← mul_assoc, hβ, ← mul_assoc, hc c, mul_assoc, hβ]
  apply hnz
  apply hnz
  simp only [mul_add, e]
  noncomm_ring
