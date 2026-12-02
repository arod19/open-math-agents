import OMAStatements.S_mo_268870

-- Problem: mo-268870
-- Upstream: formal-conjectures statements/mo-268870.lean (declaration OMA.S_mo_268870.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. FTC: d/dr sqrt(r^2+b^2) = r / sqrt(r^2+b^2).
-/

theorem OMA.solution : type_of% @OMA.S_mo_268870.main := by
  intro a b ha hb
  have hpos : ∀ r : ℝ, 0 < r ^ 2 + b ^ 2 := fun r => by positivity
  have hd : ∀ r ∈ Set.uIcc 0 a, HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + b ^ 2))
      (r / Real.sqrt (r ^ 2 + b ^ 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + b ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (b ^ 2)
    have := h1.sqrt (hpos r).ne'
    convert this using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [Real.sqrt_sq hb.le]
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_id
    · exact (Continuous.continuousOn (by fun_prop))
    · intro r _; exact (Real.sqrt_pos.mpr (hpos r)).ne'
