import OMAStatements.S_mo_234490

-- Problem: mo-234490
-- Upstream: formal-conjectures statements/mo-234490.lean (declaration OMA.S_mo_234490.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. differentiate A x^theta H(x) with the rpow rule and eliminate A v^theta H v using the first relation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH h1 h2
  have hd : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      (A * (θ * v ^ (θ - 1)) * H v + A * v ^ θ * deriv H v) v :=
    ((Real.hasDerivAt_rpow_const (Or.inl hv.ne')).const_mul A).mul hH.hasDerivAt
  rw [hd.deriv] at h2
  have hp : v ^ θ = v ^ (θ - 1) * v := by
    rw [← Real.rpow_add_one hv.ne', sub_add_cancel]
  rw [hp] at h1 h2
  have h3 : v * (v - I) * deriv H v = v * (A * (v ^ (θ - 1) * v) * H v) * deriv H v := by rw [h1]
  rw [h3]
  have : A * (v ^ (θ - 1) * v) * deriv H v = 1 - A * (θ * v ^ (θ - 1)) * H v := by linarith
  linear_combination (v * H v) * this - θ * H v * h1
