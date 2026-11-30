import OMAStatements.S_mo_83084

-- Problem: mo-83084
-- Upstream: formal-conjectures statements/mo-83084.lean (declaration OMA.S_mo_83084.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |b| = sqrt(b^2) <= sqrt(ac) = sqrt a sqrt c; square the bound for the second part.
-/

theorem OMA.solution : type_of% @OMA.S_mo_83084.main := by
  intro a b c ha hc h
  have hs : 0 < Real.sqrt a * Real.sqrt c := by positivity
  have hb : |b| ≤ Real.sqrt a * Real.sqrt c := by
    rw [← Real.sqrt_mul ha.le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have h1 : |b / (Real.sqrt a * Real.sqrt c)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs, div_le_one hs]
    exact hb
  refine ⟨h1, ?_⟩
  have h2 : (b / (Real.sqrt a * Real.sqrt c)) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (b / (Real.sqrt a * Real.sqrt c))]
  linarith
