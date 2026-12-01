import OMAStatements.S_mo_456216

-- Problem: mo-456216
-- Upstream: formal-conjectures statements/mo-456216.lean (declaration OMA.S_mo_456216.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Supremum of pointwise distances: zero on the diagonal, symmetric, triangle inequality termwise; zero forces f x = g x at n = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  have self : ∀ f : X → X, OMA.S_mo_456216.iterateDist f f = 0 := by
    intro f
    unfold OMA.S_mo_456216.iterateDist
    refine le_antisymm (iSup₂_le fun x n => ?_) zero_le
    simp
  refine ⟨self f, ?_, ?_, ?_⟩
  · unfold OMA.S_mo_456216.iterateDist
    congr 1; funext x; congr 1; funext n; exact edist_comm _ _
  · unfold OMA.S_mo_456216.iterateDist
    refine iSup₂_le fun x n => ?_
    exact (edist_triangle _ _ _).trans (add_le_add
      (le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x n)
      (le_iSup₂ (f := fun x n => edist (g^[n] x) (h^[n] x)) x n))
  · constructor
    · intro h0
      funext x
      have h1 : edist (f^[1] x) (g^[1] x) = 0 := by
        apply le_antisymm _ zero_le
        rw [← h0]
        exact le_iSup₂ (f := fun x n => edist (f^[n] x) (g^[n] x)) x 1
      simpa using h1
    · rintro rfl; exact self f
