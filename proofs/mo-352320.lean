import OMAStatements.S_mo_352320

-- Problem: mo-352320
-- Upstream: formal-conjectures statements/mo-352320.lean (declaration OMA.S_mo_352320.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. C s = (X + C s) - X lies in the ideal and is a unit.
-/

theorem OMA.solution : type_of% @OMA.S_mo_352320.main := by
  refine ⟨?_, fun s hs => ?_⟩
  · simp [OMA.S_mo_352320.fiber]
  · have h1 : (Polynomial.X : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have h2 : (Polynomial.X + Polynomial.C s : Polynomial ℚ) ∈ OMA.S_mo_352320.fiber s :=
      Ideal.subset_span (by simp)
    have h3 : Polynomial.C s ∈ OMA.S_mo_352320.fiber s := by
      simpa using Ideal.sub_mem _ h2 h1
    exact Ideal.eq_top_of_isUnit_mem _ h3 (Polynomial.isUnit_C.mpr hs.isUnit)
