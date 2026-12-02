import OMAStatements.S_mo_235410

-- Problem: mo-235410
-- Upstream: formal-conjectures statements/mo-235410.lean (declaration OMA.S_mo_235410.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. chain/quotient rule: u_t = -c cos x/D and u_xx + u_x^2 = -c cos x/D with c = a e^(-t); cos is 2pi-periodic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235410.main := by
  intro a t x hD
  have hu : ∀ s y, OMA.S_mo_235410.u a s y = Real.log (1 + a * Real.exp (-s) * Real.cos y) :=
    fun _ _ => rfl
  simp only [hu]
  refine ⟨?_, by rw [Real.cos_add_two_pi]⟩
  have ht : HasDerivAt (fun s => Real.log (1 + a * Real.exp (-s) * Real.cos x))
      (a * (Real.exp (-t) * -1) * Real.cos x / (1 + a * Real.exp (-t) * Real.cos x)) t :=
    ((((hasDerivAt_neg t).exp.const_mul a).mul_const (Real.cos x)).const_add 1).log hD
  have hx : ∀ y, 1 + a * Real.exp (-t) * Real.cos y ≠ 0 →
      HasDerivAt (fun y => Real.log (1 + a * Real.exp (-t) * Real.cos y))
        (a * Real.exp (-t) * -Real.sin y / (1 + a * Real.exp (-t) * Real.cos y)) y :=
    fun y hy => (((Real.hasDerivAt_cos y).const_mul (a * Real.exp (-t))).const_add 1).log hy
  have hcont : Continuous fun y => 1 + a * Real.exp (-t) * Real.cos y := by fun_prop
  have hev : ∀ᶠ y in nhds x, 1 + a * Real.exp (-t) * Real.cos y ≠ 0 :=
    hcont.continuousAt.eventually_ne hD
  have hevd : deriv (fun y => Real.log (1 + a * Real.exp (-t) * Real.cos y)) =ᶠ[nhds x]
      fun y => a * Real.exp (-t) * -Real.sin y / (1 + a * Real.exp (-t) * Real.cos y) := by
    filter_upwards [hev] with y hy
    exact (hx y hy).deriv
  have h2 : HasDerivAt (fun y => a * Real.exp (-t) * -Real.sin y / (1 + a * Real.exp (-t) * Real.cos y))
      ((a * Real.exp (-t) * -Real.cos x * (1 + a * Real.exp (-t) * Real.cos x) -
        a * Real.exp (-t) * -Real.sin x * (a * Real.exp (-t) * -Real.sin x)) /
        (1 + a * Real.exp (-t) * Real.cos x) ^ 2) x :=
    (((Real.hasDerivAt_sin x).neg.const_mul (a * Real.exp (-t))).div
      (((Real.hasDerivAt_cos x).const_mul (a * Real.exp (-t))).const_add 1) hD)
  rw [ht.deriv, hevd.deriv_eq, h2.deriv, (hx x hD).deriv]
  field_simp
  ring
