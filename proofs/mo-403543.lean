import OMAStatements.S_mo_403543

-- Problem: mo-403543
-- Upstream: formal-conjectures statements/mo-403543.lean (declaration OMA.S_mo_403543.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |ad - cb| <= 2AB < M and M divides it, so it is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403543.main := by
  intro a b c d A B M hA hB ha hc hb hd hsize hcong
  have e1 : |a * d| ≤ A * B := by rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hA
  have e2 : |c * b| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hc hb (abs_nonneg _) hA
  obtain ⟨e1a, e1b⟩ := abs_le.mp e1
  obtain ⟨e2a, e2b⟩ := abs_le.mp e2
  have h1 : |a * d - c * b| < M := abs_lt.mpr ⟨by linarith, by linarith⟩
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hcong h1)
