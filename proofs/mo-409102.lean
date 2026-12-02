import OMAStatements.S_mo_409102

-- Problem: mo-409102
-- Upstream: formal-conjectures statements/mo-409102.lean (declaration OMA.S_mo_409102.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. three cases for the clip value; each inequality is linear.
-/

theorem OMA.solution : type_of% @OMA.S_mo_409102.main := by
  intro c hc x
  have key : ∀ w, (w ≤ -c ∧ OMA.S_mo_409102.clip c w = -c) ∨
      (-c ≤ w ∧ w ≤ c ∧ OMA.S_mo_409102.clip c w = w) ∨ (c ≤ w ∧ OMA.S_mo_409102.clip c w = c) := by
    intro w
    unfold OMA.S_mo_409102.clip
    rcases le_total w c with h1 | h1
    · rcases le_total (-c) w with h2 | h2
      · right; left; exact ⟨h2, h1, by rw [min_eq_right h1, max_eq_right h2]⟩
      · left; exact ⟨h2, by rw [min_eq_right h1, max_eq_left h2]⟩
    · right; right; exact ⟨h1, by rw [min_eq_left h1, max_eq_right (by linarith)]⟩
  refine ⟨?_, fun y hy => ?_, fun z => ?_⟩
  · rcases key x with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h, abs_le] <;> constructor <;> linarith
  · rw [abs_le] at hy
    rcases key x with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h, abs_le] <;> constructor <;>
      linarith [le_abs_self (y - x), neg_abs_le (y - x)]
  · rcases key x with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;>
    rcases key z with ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, h'⟩ <;> rw [h, h', abs_le] <;> constructor <;>
      linarith [le_abs_self (x - z), neg_abs_le (x - z)]
