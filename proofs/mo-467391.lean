import OMAStatements.S_mo_467391

-- Problem: mo-467391
-- Upstream: formal-conjectures statements/mo-467391.lean (declaration OMA.S_mo_467391.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f = 0 almost everywhere so the integral is 0; the preimage of (1/2, inf) is {0}, not open.
-/

theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  refine ⟨fun ξ => ?_, fun hc => ?_⟩
  · have hne : ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ≠ 0 := by
      rw [MeasureTheory.ae_iff]; simp
    have h0 : (fun x : ℝ => ((f x : ℝ) : ℂ) * Complex.exp (-(ξ * x) * Complex.I)) =ᵐ[MeasureTheory.volume] 0 := by
      filter_upwards [hne] with x hx
      simp [f, hx]
    rw [MeasureTheory.integral_congr_ae h0]
    simp
  · have h1 : IsOpen (f ⁻¹' Set.Ioi (1 / 2)) := isOpen_Ioi.preimage hc
    have h2 : f ⁻¹' Set.Ioi (1 / 2) = {0} := by
      ext x
      by_cases hx : x = 0 <;> simp [f, hx] <;> norm_num
    rw [h2] at h1
    exact not_isOpen_singleton 0 h1
