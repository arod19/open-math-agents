import OMAStatements.S_mo_343379

-- Problem: mo-343379
-- Upstream: formal-conjectures statements/mo-343379.lean (declaration OMA.S_mo_343379.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. fibers of size <= 1 means injective, and injective = bijective on Fin n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343379.main := by
  intro n f
  rw [← Finite.injective_iff_bijective]
  constructor
  · intro h x y hxy
    have := h (f y)
    rw [Finset.card_le_one] at this
    exact this x (by simp [hxy]) y (by simp)
  · intro h y
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h (ha.trans hb.symm)
