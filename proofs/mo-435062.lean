import OMAStatements.S_mo_435062

-- Problem: mo-435062
-- Upstream: formal-conjectures statements/mo-435062.lean (declaration OMA.S_mo_435062.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. only x = 1 has x mod d = 1 on [1, d] (x = d gives 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_435062.main := by
  intro d hd
  rw [Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, pow_one, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h⟩
    rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at h
    rcases Nat.lt_or_ge x d with hx | hx
    · rwa [Nat.mod_eq_of_lt hx] at h
    · have : x = d := by omega
      subst this
      simp at h
  · rintro rfl
    exact ⟨⟨le_rfl, by omega⟩, rfl⟩
