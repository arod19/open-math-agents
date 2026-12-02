import OMAStatements.S_mo_48026

-- Problem: mo-48026
-- Upstream: formal-conjectures statements/mo-48026.lean (declaration OMA.S_mo_48026.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u(1-u) <= 1/4; at s = t/log 2, e^(-log 2) = 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro t ht
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨fun s hs => ?_, by positivity, ?_⟩
  · nlinarith [sq_nonneg (Real.exp (-t / s) - 1 / 2)]
  · rw [show -t / (t / Real.log 2) = -Real.log 2 by field_simp, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
