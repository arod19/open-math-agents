import OMAStatements.S_mo_237986

-- Problem: mo-237986
-- Upstream: formal-conjectures statements/mo-237986.lean (declaration OMA.S_mo_237986.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. L' = e^(2x), L'' = 2e^(2x); R' = e^(-2x), R'' = -2e^(-2x).
-/

theorem OMA.solution : type_of% @OMA.S_mo_237986.main := by
  intro x
  have hL1 : ∀ x, HasDerivAt OMA.S_mo_237986.L (Real.exp (2 * x)) x := fun x =>
    (((hasDerivAt_id' x).const_mul 2).exp.div_const 2).congr_deriv (by ring)
  have hL2 : ∀ x, HasDerivAt (fun x => Real.exp (2 * x)) (2 * Real.exp (2 * x)) x := fun x =>
    ((hasDerivAt_id' x).const_mul 2).exp.congr_deriv (by ring)
  have hR1 : ∀ x, HasDerivAt OMA.S_mo_237986.R (Real.exp (-2 * x)) x := fun x =>
    ((((hasDerivAt_id' x).const_mul (-2)).exp.div_const 2).const_sub 1).congr_deriv (by ring)
  have hR2 : ∀ x, HasDerivAt (fun x => Real.exp (-2 * x)) (-2 * Real.exp (-2 * x)) x := fun x =>
    ((hasDerivAt_id' x).const_mul (-2)).exp.congr_deriv (by ring)
  have hdL : deriv OMA.S_mo_237986.L = fun x => Real.exp (2 * x) := funext fun x => (hL1 x).deriv
  have hdR : deriv OMA.S_mo_237986.R = fun x => Real.exp (-2 * x) := funext fun x => (hR1 x).deriv
  rw [hdL, hdR, (hL2 x).deriv, (hR2 x).deriv, (hL2 0).deriv, (hR2 0).deriv]
  simp only [OMA.S_mo_237986.L, OMA.S_mo_237986.R]
  refine ⟨by ring, by ring, by norm_num, by norm_num, by norm_num, by norm_num⟩
