import OMAStatements.S_mo_149436

-- Problem: mo-149436
-- Upstream: formal-conjectures statements/mo-149436.lean (declaration OMA.S_mo_149436.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f' = -6x e^(-x^2), f''(0) = -6, f'(0) = 0, f(0) = 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have hd : ∀ x : ℝ, HasDerivAt f (-6 * x * Real.exp (-x ^ 2)) x := by
    intro x
    have h := (((hasDerivAt_pow 2 x).neg).exp).const_mul 3
    exact h.congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; simp only [Pi.neg_apply]; ring)
  have hdf : deriv f = fun x => -6 * x * Real.exp (-x ^ 2) := funext fun x => (hd x).deriv
  have hd2 : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-6)).mul (((hasDerivAt_pow 2 (0 : ℝ)).neg).exp)
    exact h.congr_deriv (by simp)
  refine ⟨by simp [f], fun x => ?_, ?_⟩
  · simp only [f]
    have : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    linarith
  · rw [(hd 0).deriv, hdf, hd2.deriv]
    norm_num [f]
