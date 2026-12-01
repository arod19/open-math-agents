import OMAStatements.S_mo_226453

-- Problem: mo-226453
-- Upstream: formal-conjectures statements/mo-226453.lean (declaration OMA.S_mo_226453.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |t^n|^2 = (t^2)^n, a geometric series.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226453.main := by
  intro t
  have e : (fun n : ℕ => |t ^ n| ^ 2) = fun n => (t ^ 2) ^ n := by
    funext n
    rw [sq_abs, ← pow_mul, mul_comm, pow_mul]
  rw [e, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t),
    sq_lt_one_iff_abs_lt_one]
