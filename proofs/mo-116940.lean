import OMAStatements.S_mo_116940

-- Problem: mo-116940
-- Upstream: formal-conjectures statements/mo-116940.lean (declaration OMA.S_mo_116940.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. derivative 0 in char 0 means constant; constant with p(0)=0 is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_116940.main := by
  intro p hp h0 hd
  have hdeg := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hd
  rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg] at hp h0
  simp at h0
  exact hp (by simp [h0])
