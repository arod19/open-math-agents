import OMAStatements.S_mo_316450

-- Problem: mo-316450
-- Upstream: formal-conjectures statements/mo-316450.lean (declaration OMA.S_mo_316450.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sign values are +-1 so all 4 pairs count; 1 <= 2 e^(-c) means -c >= -log 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316450.main := by
  refine ⟨by decide, fun c hc => ?_⟩
  have h2 : Real.log (1 / 2) ≤ -c := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  rw [one_div, Real.log_inv] at h2
  linarith
