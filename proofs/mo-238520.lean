import OMAStatements.S_mo_238520

-- Problem: mo-238520
-- Upstream: formal-conjectures statements/mo-238520.lean (declaration OMA.S_mo_238520.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. dL/dv = 6v, dL/du = R u - k u^3; differentiate 6 phi'.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238520.main := by
  intro R k φ x hd
  have hv : ∀ u v, deriv (fun v => OMA.S_mo_238520.L R k u v) v = 6 * v := by
    intro u v
    have : HasDerivAt (fun v => OMA.S_mo_238520.L R k u v) (6 * v) v := by
      unfold OMA.S_mo_238520.L
      have := (((hasDerivAt_pow 2 v).const_mul 3).add_const ((R / 2) * u ^ 2)).sub_const ((k / 4) * u ^ 4)
      exact this.congr_deriv (by rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]; push_cast; ring)
    exact this.deriv
  have hu : ∀ u v, deriv (fun u => OMA.S_mo_238520.L R k u v) u = R * u - k * u ^ 3 := by
    intro u v
    have : HasDerivAt (fun u => OMA.S_mo_238520.L R k u v) (R * u - k * u ^ 3) u := by
      unfold OMA.S_mo_238520.L
      have := (((hasDerivAt_pow 2 u).const_mul (R / 2)).const_add (3 * v ^ 2)).sub
        ((hasDerivAt_pow 4 u).const_mul (k / 4))
      exact this.congr_deriv (by
        rw [show (2 : ℕ) - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl, pow_one]; push_cast; ring)
    exact this.deriv
  simp_rw [hv, hu]
  rw [deriv_const_mul _ hd]
  ring
