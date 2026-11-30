import OMAStatements.S_mo_215895

-- Problem: mo-215895
-- Upstream: formal-conjectures statements/mo-215895.lean (declaration OMA.S_mo_215895.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Color by parity; consecutive integers differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_215895.main := by
  intro edges he
  refine ⟨fun i => i % 2, fun i => Nat.mod_two_eq_zero_or_one i, fun e hee => ?_⟩
  obtain ⟨i, rfl⟩ := he e hee
  exact ⟨i, by simp, i + 1, by simp, by show i % 2 ≠ (i + 1) % 2; omega⟩
