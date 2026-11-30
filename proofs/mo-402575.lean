import OMAStatements.S_mo_402575

-- Problem: mo-402575
-- Upstream: formal-conjectures statements/mo-402575.lean (declaration OMA.S_mo_402575.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. entrywise 2x2 computation with 1 - r^2 > 0; the sum is 2(1-r)/(1-r^2) = 2/(1+r).
-/

theorem OMA.solution : type_of% @OMA.S_mo_402575.main := by
  intro r hr0 hr1 K J
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  have hne : 1 - r ^ 2 ≠ 0 := hpos.ne'
  have hr : 0 < 1 + r := by linarith
  have hsum : (∑ i, ∑ j, J i j) = 2 / (1 + r) := by
    simp [J, Fin.sum_univ_two]
    field_simp
    ring
  refine ⟨?_, hsum, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K, J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · rw [hsum, div_le_iff₀ hr]
    linarith
