import OMAStatements.S_mo_262560

-- Problem: mo-262560
-- Upstream: formal-conjectures statements/mo-262560.lean (declaration OMA.S_mo_262560.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. C t = A exp(t log(B/A)); the log of a unit complex number has real part 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    norm_num at hA
  have hBA : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
  have hBA0 : B / A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hBA
    norm_num at hBA
  have hre : (Complex.log (B / A)).re = 0 := by rw [Complex.log_re, hBA, Real.log_one]
  refine ⟨fun t => A * Complex.exp (t * Complex.log (B / A)), by fun_prop, by simp, ?_, ?_⟩
  · simp only [Complex.ofReal_one, one_mul, Complex.exp_log hBA0]
    field_simp
  · intro t
    rw [norm_mul, hA, one_mul, Complex.norm_exp]
    simp [hre]
