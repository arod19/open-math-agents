import OMAStatements.S_mo_355437

-- Problem: mo-355437
-- Upstream: formal-conjectures statements/mo-355437.lean (declaration OMA.S_mo_355437.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. log(h/n) < 0 since 0 < h/n < 1; the integrand (X-m)^2 is nonnegative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  refine ⟨?_, MeasureTheory.integral_nonneg fun ω => sq_nonneg _⟩
  have : Real.log (h / n) < 0 := Real.log_neg (div_pos hh (by linarith)) (by rw [div_lt_one (by linarith)]; exact hn)
  exact mul_neg_of_pos_of_neg hh this
