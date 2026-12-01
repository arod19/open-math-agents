import OMAStatements.S_mo_408210

-- Problem: mo-408210
-- Upstream: formal-conjectures statements/mo-408210.lean (declaration OMA.S_mo_408210.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take v = single m 1 with m outside s.
-/

theorem OMA.solution : type_of% @OMA.S_mo_408210.main := by
  intro s c
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  refine ⟨Finsupp.single m 1, ?_⟩
  rw [Finsupp.sum_single_index rfl]
  simp [Finsupp.single_apply, hm]
