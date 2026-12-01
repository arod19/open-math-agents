import OMAStatements.S_mo_446440

-- Problem: mo-446440
-- Upstream: formal-conjectures statements/mo-446440.lean (declaration OMA.S_mo_446440.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integrand is the derivative of (k1 cos^2 u + k3 sin^2 u) du v by the ODE (linear_combination v * ode); the fundamental theorem of calculus and v(a) = v(b) = 0 give 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_446440.main := by
  intro a b k1 k3 ep E u du ddu v dv hu hdu hv hducont hdducont hdvcont hv_a hv_b hode
  have uc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have vc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  have key : ∀ x, HasDerivAt (fun x => (k1 * Real.cos (u x) ^ 2 + k3 * Real.sin (u x) ^ 2) * du x * v x)
      (((k3-k1)*Real.sin (u x)*Real.cos (u x)*(du x)^2 - ep*E^2*Real.sin (u x)*Real.cos (u x))*v x +
        (k1*(Real.cos (u x))^2+k3*(Real.sin (u x))^2)*du x*dv x) x := by
    intro x
    have hc : HasDerivAt (fun x => Real.cos (u x)) (-Real.sin (u x) * du x) x := (hu x).cos
    have hs : HasDerivAt (fun x => Real.sin (u x)) (Real.cos (u x) * du x) x := (hu x).sin
    have hc2 : HasDerivAt (fun x => Real.cos (u x) ^ 2) _ x := hc.pow 2
    have hs2 : HasDerivAt (fun x => Real.sin (u x) ^ 2) _ x := hs.pow 2
    have hP := (((hc2.const_mul k1).add (hs2.const_mul k3)).mul (hdu x)).mul (hv x)
    refine hP.congr_deriv ?_
    have h := hode x
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, Pi.add_apply, Pi.mul_apply]
    linear_combination (v x) * h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => key x) ?_]
  · simp [hv_a, hv_b]
  · apply Continuous.intervalIntegrable
    fun_prop
