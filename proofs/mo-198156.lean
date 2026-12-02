import OMAStatements.S_mo_198156

-- Problem: mo-198156
-- Upstream: formal-conjectures statements/mo-198156.lean (declaration OMA.S_mo_198156.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. direct: -y=y iff y=0, then x^2=1 factors as (x-1)(x+1)=0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨fun p q h => ?_, fun x y h => ⟨by rw [neg_sq]; exact h, ?_⟩⟩
  · simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · constructor
    · intro hy
      have y0 : y = 0 := by linarith
      refine ⟨?_, y0⟩
      subst y0
      have : (x - 1) * (x + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · left; linarith
      · right; linarith
    · rintro ⟨-, rfl⟩
      simp
