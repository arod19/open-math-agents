import OMAStatements.S_mo_467019

-- Problem: mo-467019
-- Upstream: formal-conjectures statements/mo-467019.lean (declaration OMA.S_mo_467019.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u' = 2x e^(x^2), u'' = (2 + 4x^2) e^(x^2); a constant c would have to be -2 at x = 0 and -6 at x = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467019.main := by
  have hu : OMA.S_mo_467019.u = fun x => Real.exp (x ^ 2) := rfl
  have d1 : ∀ x, HasDerivAt OMA.S_mo_467019.u (Real.exp (x ^ 2) * (2 * x)) x := by
    intro x
    rw [hu]
    have := (hasDerivAt_pow 2 x).exp
    simpa [mul_comm] using this
  have hd1 : deriv OMA.S_mo_467019.u = fun x => Real.exp (x ^ 2) * (2 * x) := funext fun x => (d1 x).deriv
  have d2 : ∀ x, HasDerivAt (fun x => Real.exp (x ^ 2) * (2 * x))
      (Real.exp (x ^ 2) * (2 * x) * (2 * x) + Real.exp (x ^ 2) * 2) x := by
    intro x
    have h := (d1 x).mul ((hasDerivAt_id x).const_mul 2)
    rw [hu] at h
    exact h.congr_deriv (by simp)
  have key : ∀ x, -(deriv (deriv OMA.S_mo_467019.u) x) = -(2 + 4 * x ^ 2) * OMA.S_mo_467019.u x := by
    intro x
    rw [hd1, (d2 x).deriv, hu]
    ring
  refine ⟨?_, ?_, key, ?_⟩
  · rw [hu]; exact Real.contDiff_exp.comp (contDiff_id.pow 2)
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).neg
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc 1
    rw [key, hu] at h0 h1
    simp at h0 h1
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have hc2 : c = -2 := by linarith
    rw [hc2] at h1
    nlinarith
