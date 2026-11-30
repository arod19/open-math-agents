import OMAStatements.S_mo_457329

-- Problem: mo-457329
-- Upstream: formal-conjectures statements/mo-457329.lean (declaration OMA.S_mo_457329.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Expand; the difference is (t - u) x y with |x y| <= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_457329.main := by
  intro t u x y z
  refine ⟨by simp only [OMA.S_mo_457329.op]; ring, fun hx hy => ?_⟩
  simp only [OMA.S_mo_457329.op]
  have e : x + y + t * x * y - (x + y + u * x * y) = (t - u) * (x * y) := by ring
  rw [e, abs_mul]
  have hxy : |x * y| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg y]
  calc |t - u| * |x * y| ≤ |t - u| * 1 := mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
    _ = |t - u| := mul_one _
