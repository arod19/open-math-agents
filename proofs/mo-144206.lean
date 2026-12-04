import OMAStatements.S_mo_144206

-- Problem: mo-144206
-- Upstream: formal-conjectures statements/mo-144206.lean (declaration OMA.S_mo_144206.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. eps * x = inr(x.fst) in the dual numbers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_144206.main := by
  have key : ∀ x : OMA.S_mo_144206.A, OMA.S_mo_144206.eps * x = TrivSqZeroExt.inr x.fst := by
    intro x
    ext <;> simp [OMA.S_mo_144206.eps]
  refine ⟨?_, ?_, fun x => ?_, fun x hx => ?_⟩
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp [OMA.S_mo_144206.eps] at this
  · rw [key]; simp [OMA.S_mo_144206.eps]
  · rw [key]
    constructor
    · intro h
      have hf : x.fst = 0 := by simpa using congrArg TrivSqZeroExt.snd h
      refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
      rw [key]
      ext <;> simp [hf]
    · rintro ⟨y, hy⟩
      rw [← hy, key]
      simp
  · rw [key, hx]
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
