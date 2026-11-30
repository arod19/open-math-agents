import OMAStatements.S_mo_333515

-- Problem: mo-333515
-- Upstream: formal-conjectures statements/mo-333515.lean (declaration OMA.S_mo_333515.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. induction on n; ring isomorphisms preserve irreducibility.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333515.main := by
  intro R _ _ φ x
  constructor
  · intro hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (MulEquiv.irreducible_iff φ).mpr ih
  · intro h
    simpa using h 0
