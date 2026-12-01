import OMAStatements.S_mo_393725

-- Problem: mo-393725
-- Upstream: formal-conjectures statements/mo-393725.lean (declaration OMA.S_mo_393725.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |x - y|^2 = 2 - 2 cos theta = 4 sin^2(theta/2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_393725.main := by
  intro E _ _ x y θ hx hy hxy
  have h1 : dist x y ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy, hxy]
    have hc := Real.cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc
    have hs := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  exact ⟨h1, by rw [h1]⟩
