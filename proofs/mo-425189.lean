import OMAStatements.S_mo_425189

-- Problem: mo-425189
-- Upstream: formal-conjectures statements/mo-425189.lean (declaration OMA.S_mo_425189.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. cos^2 + sin^2 = 1 over n^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425189.main := by
  intro n hn t
  rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
