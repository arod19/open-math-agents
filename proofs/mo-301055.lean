import OMAStatements.S_mo_301055

-- Problem: mo-301055
-- Upstream: formal-conjectures statements/mo-301055.lean (declaration OMA.S_mo_301055.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = a^2 gives x^(2k+2) = a^(4k+4) = a^q * a = a^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_301055.main := by
  intro K _ _ k hK x ⟨a, ha⟩
  subst ha
  have h := FiniteField.pow_card a
  rw [hK] at h
  calc ((a ^ 2) ^ (k + 1)) ^ 2 = a ^ (4 * k + 3) * a := by ring
    _ = a ^ 2 := by rw [h]; ring
