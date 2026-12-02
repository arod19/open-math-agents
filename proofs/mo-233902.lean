import OMAStatements.S_mo_233902

-- Problem: mo-233902
-- Upstream: formal-conjectures statements/mo-233902.lean (declaration OMA.S_mo_233902.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |t-x| + |t-y| >= y - x and min w v <= w, v.
-/

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have h1 : y - x ≤ |t - x| + |t - y| := by
      have := abs_sub_le y t x
      rw [abs_of_nonneg (by linarith : 0 ≤ y - x), abs_sub_comm y t] at this
      linarith
    have hm0 : 0 ≤ min w v := le_min hw hv
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg (t - x)),
      mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg (t - y)),
      mul_le_mul_of_nonneg_left h1 hm0]
  · rw [sub_self, abs_zero, abs_of_nonpos (by linarith), min_eq_right h]; ring
  · rw [sub_self, abs_zero, abs_of_nonneg (by linarith), min_eq_left h]; ring
