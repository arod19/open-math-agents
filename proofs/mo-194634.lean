import OMAStatements.S_mo_194634

-- Problem: mo-194634
-- Upstream: formal-conjectures statements/mo-194634.lean (declaration OMA.S_mo_194634.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Chain rule for c exp(-phi).
-/

theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  exact ⟨(h.neg.exp.const_mul c).congr_deriv (by simp only [Pi.neg_apply]; ring), by ring⟩
