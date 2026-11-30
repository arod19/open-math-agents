import OMAStatements.S_mo_429995

-- Problem: mo-429995
-- Upstream: formal-conjectures statements/mo-429995.lean (declaration OMA.S_mo_429995.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trace (P A^k Q) = trace (Q P A^k).
-/

theorem OMA.solution : type_of% @OMA.S_mo_429995.main := by
  intro n A P Q h k
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
