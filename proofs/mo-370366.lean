import OMAStatements.S_mo_370366

-- Problem: mo-370366
-- Upstream: formal-conjectures statements/mo-370366.lean (declaration OMA.S_mo_370366.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take e0 = f as an equivalence and e1 = id; conversely cancel the equivalences.
-/

theorem OMA.solution : type_of% @OMA.S_mo_370366.main := by
  intro K V _ _ _ f g
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨LinearEquiv.ofLinear f g (LinearMap.ext h2) (LinearMap.ext h1), LinearEquiv.refl K V,
      fun x => rfl, fun x => h2 x⟩
  · rintro ⟨e₀, e₁, h1, h2⟩
    constructor
    · intro x
      apply e₀.injective
      rw [h2, h1]
    · intro x
      apply e₁.injective
      rw [h1, h2]
