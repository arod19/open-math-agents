import OMAStatements.S_mo_362083

-- Problem: mo-362083
-- Upstream: formal-conjectures statements/mo-362083.lean (declaration OMA.S_mo_362083.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. exp(-log 2) = 1/2; exp(-1) exp(1) = 1 and exp(-2) < 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362083.main := by
  have h2 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine ⟨h2, ?_, ?_⟩
  · rw [h2]; norm_num
  · rw [h2, ← Real.exp_add]
    have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num
    intro h
    linarith
