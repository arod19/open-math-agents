import OMAStatements.S_mo_238590

-- Problem: mo-238590
-- Upstream: formal-conjectures statements/mo-238590.lean (declaration OMA.S_mo_238590.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. t = 1/(2(C+1)); det(A t - t I) = 0 and the entries differ by t^2/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  set t : ℝ := 1 / (2 * (C + 1)) with ht
  have ht0 : 0 < t := by positivity
  have hte : t * (2 * (C + 1)) = 1 := by rw [ht]; field_simp
  refine ⟨t, ht0, by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp [OMA.S_mo_238590.A]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_238590.A, Matrix.mul_apply] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_238590.A] <;>
      (rw [abs_le]; constructor <;> nlinarith [sq_nonneg t])
