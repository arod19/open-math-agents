import OMAStatements.S_mo_280634

-- Problem: mo-280634
-- Upstream: formal-conjectures statements/mo-280634.lean (declaration OMA.S_mo_280634.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the product rule at the double root X = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := by
  intro t
  simp only [OMA.S_mo_280634.f]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow, sq] <;> ring
