import OMAStatements.S_mo_312624

-- Problem: mo-312624
-- Upstream: formal-conjectures statements/mo-312624.lean (declaration OMA.S_mo_312624.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trace (P A Q) = trace (Q P A) = trace A.
-/

theorem OMA.solution : type_of% @OMA.S_mo_312624.main := by
  intro n m A B P Q hPQ hQP hB
  rw [hB, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul]
