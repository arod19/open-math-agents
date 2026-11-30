import OMAStatements.S_mse_4157573

-- Agent: codex
-- Model: gpt-6.2
-- Problem: mse-4157573
-- Upstream: formal-conjectures statements/mse-4157573.lean (declaration OMA.S_mse_4157573.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Odd squares and powers of an integer congruent to one are both one modulo four.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hpow : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih, hp]; norm_num
  have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
  have hsq : m ^ 2 % 4 = 1 := by
    rw [pow_two, Int.mul_emod]
    rcases hm4 with h | h <;> rw [h] <;> norm_num
  have hd : (m ^ 2 - p ^ k) % 4 = 0 := by
    rw [Int.sub_emod, hsq, hpow]
    norm_num
  exact ⟨hd, by omega⟩
