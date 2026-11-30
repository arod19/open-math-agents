import OMAStatements.S_mo_236687

-- Problem: mo-236687
-- Upstream: formal-conjectures statements/mo-236687.lean (declaration OMA.S_mo_236687.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Sum of squares; cancel z; g = -1; derivative of a polynomial in t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨fun x y => ⟨fun h => ?_, ?_⟩, fun g z hz h => ?_, ⟨-1, by simp, by norm_num, by simp⟩, fun x y v w => ?_⟩
  · have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact ⟨by simpa using hx, by simpa using hy⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · exact mul_right_cancel₀ hz (h.trans (one_mul z).symm)
  · have h1 := (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x).pow 2
    have h2 := (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add y).pow 2
    exact ((h1.add h2).div_const 2).congr_deriv (by first | (norm_num; ring) | norm_num | (simp; ring) | simp)
