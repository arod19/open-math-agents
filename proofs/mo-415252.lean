import OMAStatements.S_mo_415252

-- Problem: mo-415252
-- Upstream: formal-conjectures statements/mo-415252.lean (declaration OMA.S_mo_415252.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the set is [t, 1-t], of length 1 - 2t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415252.main := by
  intro t ht ht'
  have hs : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ min u (1 - u)} = Set.Icc t (1 - t) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2, h3⟩
      constructor <;> linarith
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h2, by linarith⟩
  rw [hs, Real.volume_Icc]
  congr 1
  ring
