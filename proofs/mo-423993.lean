import OMAStatements.S_mo_423993

-- Problem: mo-423993
-- Upstream: formal-conjectures statements/mo-423993.lean (declaration OMA.S_mo_423993.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The solution is a constant plus a multiple of log|z|, harmonic off 0 (AnalyticAt.harmonicAt_log_norm); the boundary values follow from log R /= log r.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log r < Real.log R := Real.log_lt_log hr hR
  have hne : Real.log R - Real.log r ≠ 0 := by linarith
  refine ⟨fun z hz1 hz2 => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz1; linarith
    have e : OMA.S_mo_423993.solution r R a b =
        (fun _ : ℂ => a - (b - a) / (Real.log R - Real.log r) * Real.log r) +
          ((b - a) / (Real.log R - Real.log r)) • (fun z : ℂ => Real.log ‖z‖) := by
      funext w
      simp only [OMA.S_mo_423993.solution, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact (InnerProductSpace.harmonicAt_const _).add
      (InnerProductSpace.HarmonicAt.const_smul (AnalyticAt.harmonicAt_log_norm analyticAt_id hz0))
  · simp [OMA.S_mo_423993.solution, hz]
  · simp only [OMA.S_mo_423993.solution, hz]
    rw [div_mul_cancel₀ _ hne]
    ring
