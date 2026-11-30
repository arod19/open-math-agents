import OMAStatements.S_mo_138287

-- Problem: mo-138287
-- Upstream: formal-conjectures statements/mo-138287.lean (declaration OMA.S_mo_138287.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. case split on the three Booleans; the sum is 2a+b or a+2b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w h1 h2
  have m1 := le_max_left (2 * a + b) (a + 2 * b)
  have m2 := le_max_right (2 * a + b) (a + 2 * b)
  generalize max (2 * a + b) (a + 2 * b) = M at m1 m2 ⊢
  cases u <;> cases v <;> cases w <;> simp_all [OMA.S_mo_138287.weight] <;> linarith
