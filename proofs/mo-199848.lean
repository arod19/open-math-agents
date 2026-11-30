import OMAStatements.S_mo_199848

-- Problem: mo-199848
-- Upstream: formal-conjectures statements/mo-199848.lean (declaration OMA.S_mo_199848.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u is affine in t and in x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [OMA.S_mo_199848.u], ?_, ?_⟩
  · unfold OMA.S_mo_199848.u
    exact (((hasDerivAt_id' t).const_mul (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)).congr_deriv (mul_one _)
  · unfold OMA.S_mo_199848.u
    exact ((((hasDerivAt_id' x).const_mul p).add_const b).add_const (s * Real.sqrt (1 + p ^ 2) * t)).congr_deriv (mul_one p)
