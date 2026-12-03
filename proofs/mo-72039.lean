import OMAStatements.S_mo_72039

-- Problem: mo-72039
-- Upstream: formal-conjectures statements/mo-72039.lean (declaration OMA.S_mo_72039.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. t (z - (1-u)/t) = -1 gives t z = -u.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hD : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -1 := by
    have h1 := congrArg (· * (z - (1 - u) / t)) h
    rw [h1, neg_mul, inv_mul_cancel₀ hD]
  have h3 : t * ((1 - u) / t) = 1 - u := by field_simp
  have h2 : t * z = -u := by
    rw [mul_sub, h3] at h1
    linear_combination h1
  rw [eq_div_iff hz]
  linear_combination t * h2
