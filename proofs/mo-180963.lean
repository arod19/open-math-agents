import OMAStatements.S_mo_180963

-- Problem: mo-180963
-- Upstream: formal-conjectures statements/mo-180963.lean (declaration OMA.S_mo_180963.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. n = 2k or 2k + 1, then expand the square.
-/

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    have e : (2 * k) ^ 2 + 1 = 4 * (k * k) + 1 := by ring
    rw [e]
    generalize k * k = m
    omega
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    have e : (2 * k + 1) ^ 2 + 1 = 4 * (k * k + k) + 2 := by ring
    rw [e]
    generalize k * k + k = m
    omega
