import OMAStatements.S_mo_133946

-- Problem: mo-133946
-- Upstream: formal-conjectures statements/mo-133946.lean (declaration OMA.S_mo_133946.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Lagrange four-square theorem; each square is at most the sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133946.main := by
  intro n
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨a, b, c, d, h, ?_, ?_, ?_, ?_⟩ <;> rw [← h] <;>
    linarith [Nat.zero_le (a ^ 2), Nat.zero_le (b ^ 2), Nat.zero_le (c ^ 2), Nat.zero_le (d ^ 2)]
