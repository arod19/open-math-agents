import OMAStatements.S_mo_128985

-- Problem: mo-128985
-- Upstream: formal-conjectures statements/mo-128985.lean (declaration OMA.S_mo_128985.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. positivity, abs_sub_comm and abs_sub_le.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128985.main := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y z => ?_, fun x => ?_⟩ <;> simp only [OMA.S_mo_128985.d]
  · positivity
  · rw [abs_sub_comm]
  · have := abs_sub_le x y z
    linarith
  · simp
