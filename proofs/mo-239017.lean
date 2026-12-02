import OMAStatements.S_mo_239017

-- Problem: mo-239017
-- Upstream: formal-conjectures statements/mo-239017.lean (declaration OMA.S_mo_239017.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. compute the three derivatives; I^2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have d1 : deriv (fun w : ℂ => w - 2 * w ^ 2) z = 1 - 4 * z :=
    (((hasDerivAt_id' z).sub ((hasDerivAt_pow 2 z).const_mul 2)).congr_deriv
      (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)).deriv
  have d2 : deriv (fun w : ℂ => -Complex.I * (w + 2 * w ^ 2)) z = -Complex.I * (1 + 4 * z) :=
    ((((hasDerivAt_id' z).add ((hasDerivAt_pow 2 z).const_mul 2)).const_mul (-Complex.I)).congr_deriv
      (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)).deriv
  have d3 : deriv (fun w : ℂ => -2 * Complex.I * w ^ 3) z = -6 * Complex.I * z ^ 2 :=
    (((hasDerivAt_pow 3 z).const_mul (-2 * Complex.I)).congr_deriv
      (by rw [show (3 : ℕ) - 1 = 2 from rfl]; push_cast; ring)).deriv
  rw [d1, d2, d3]
  refine ⟨?_, by norm_num⟩
  linear_combination ((1 + 4 * z) ^ 2 + 36 * z ^ 4) * Complex.I_sq
