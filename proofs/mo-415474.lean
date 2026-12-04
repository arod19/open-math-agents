import OMAStatements.S_mo_415474

-- Problem: mo-415474
-- Upstream: formal-conjectures statements/mo-415474.lean (declaration OMA.S_mo_415474.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. dim U <= dim V = dim W <= dim U, and a map between spaces of equal finite dimension is injective iff surjective.
-/

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 : Module.finrank K U ≤ Module.finrank K V := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : Module.finrank K W ≤ Module.finrank K U := by
    have := LinearMap.finrank_range_le g
    rwa [LinearMap.range_eq_top.mpr hg, finrank_top] at this
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega)).mpr hg, hg⟩⟩
