import OMAStatements.S_mo_128985

-- Problem: mo-128985
-- Upstream: formal-conjectures statements/mo-128985.lean (declaration OMA.S_mo_128985.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Statement changed (now dist + c on a pseudometric space): positivity, dist_comm, dist_triangle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  intro X _ c hc
  refine ⟨fun x y => by positivity, fun x y => by rw [dist_comm], fun x y z => ?_, fun x => by simp⟩
  have := dist_triangle x y z
  linarith
