import OMAStatements.S_mo_236833

-- Problem: mo-236833
-- Upstream: formal-conjectures statements/mo-236833.lean (declaration OMA.S_mo_236833.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. induction: p(y+z)^(n+1) = p y^n (y+z) = p y^(n+1) + p y^n z.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236833.main := by
  intro R _ p y z h n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_add, ← mul_assoc, h n, add_zero, mul_assoc]
