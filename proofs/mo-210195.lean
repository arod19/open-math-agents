import OMAStatements.S_mo_210195

-- Problem: mo-210195
-- Upstream: formal-conjectures statements/mo-210195.lean (declaration OMA.S_mo_210195.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x^99 = 0 and y^99 = 0 force x = y = 0, then c = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx : x = 0 := eq_zero_of_pow_eq_zero (show x ^ 99 = 0 by linarith)
    have hy : y = 0 := eq_zero_of_pow_eq_zero (show y ^ 99 = 0 by linarith)
    subst hx hy
    refine ⟨rfl, rfl, ?_⟩
    simpa using h1
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num
