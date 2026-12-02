import OMAStatements.S_mo_282319

-- Problem: mo-282319
-- Upstream: formal-conjectures statements/mo-282319.lean (declaration OMA.S_mo_282319.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. telescoping, by induction on N with field_simp.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h4 : ((n : ℝ) + 2) ^ 2 - 1 ≠ 0 := by have := (n.cast_nonneg : (0 : ℝ) ≤ n); nlinarith
    field_simp
    ring
