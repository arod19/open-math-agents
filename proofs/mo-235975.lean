import OMAStatements.S_mo_235975

-- Problem: mo-235975
-- Upstream: formal-conjectures statements/mo-235975.lean (declaration OMA.S_mo_235975.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Rewrite each condition in terms of b / a.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235975.main := by
  intro a b
  refine ⟨⟨fun ⟨ha, hb, hab⟩ => ⟨ha, div_ne_zero hb ha, fun h => hab ((div_eq_one_iff_eq ha).mp h).symm⟩,
    fun ⟨ha, h1, h2⟩ => ⟨ha, fun hb => h1 (by rw [hb, zero_div]), fun hab => h2 (by rw [← hab, div_self ha])⟩⟩,
    fun ha => by field_simp⟩
