import OMAStatements.S_mo_445399

-- Problem: mo-445399
-- Upstream: formal-conjectures statements/mo-445399.lean (declaration OMA.S_mo_445399.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integral against a Dirac mass is evaluation; |exp(i t)| = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445399.main := by
  intro a ξ
  have h : (∫ x : ℝ, Complex.exp (-((ξ*x : ℝ) : ℂ) * Complex.I) ∂MeasureTheory.Measure.dirac a) =
      Complex.exp (-((ξ*a : ℝ) : ℂ) * Complex.I) := MeasureTheory.integral_dirac _ a
  refine ⟨h, ?_⟩
  rw [h, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
