import OMAStatements.S_mo_187801

-- Problem: mo-187801
-- Upstream: formal-conjectures statements/mo-187801.lean (declaration OMA.S_mo_187801.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite integer computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, fun p hp => ?_⟩
  simp only [OMA.S_mo_187801.points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [OMA.S_mo_187801.onCurve]
