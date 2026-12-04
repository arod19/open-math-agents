import OMAStatements.S_mo_272185

-- Problem: mo-272185
-- Upstream: formal-conjectures statements/mo-272185.lean (declaration OMA.S_mo_272185.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (U* Y U)* (U* Y U) = U* Y* Y U, and the trace is invariant under conjugation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_272185.main := by
  intro n U Y hU
  have hU' : ∀ X : Matrix (Fin n) (Fin n) ℂ, U * (U.conjTranspose * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hU']
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
