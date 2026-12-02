import OMAStatements.S_mo_333592

-- Problem: mo-333592
-- Upstream: formal-conjectures statements/mo-333592.lean (declaration OMA.S_mo_333592.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |c x| <= |c| for |x| <= 1, equality at x = 1, and |a-b| < a+b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333592.main := by
  intro a b ha hb
  have hab : 0 < a + b := by linarith
  refine ⟨fun x hx => ?_, ⟨1, by norm_num, by simp⟩, ?_⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · rw [abs_div, abs_of_pos hab, div_lt_one hab, abs_lt]
    constructor <;> linarith
