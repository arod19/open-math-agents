import OMAStatements.S_mo_458817

-- Problem: mo-458817
-- Upstream: formal-conjectures statements/mo-458817.lean (declaration OMA.S_mo_458817.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. F t = [t = 0]; F = 0 off 0 so it cannot tend to F 0 = 1.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t, F t = if t = 0 then 1 else 0 := by
    intro t
    simp only [F]
    split_ifs <;> simp
  have hF0 : F 0 = 1 := by rw [hF, if_pos rfl]
  refine ⟨hF0, fun h => ?_⟩
  have h1 : Tendsto F (𝓝[≠] 0) (𝓝 1) := by
    rw [← hF0]
    exact h.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hF, if_neg (by simpa using ht)]
  exact one_ne_zero (tendsto_nhds_unique h1 h2)
