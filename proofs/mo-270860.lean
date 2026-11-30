import OMAStatements.S_mo_270860

-- Problem: mo-270860
-- Upstream: formal-conjectures statements/mo-270860.lean (declaration OMA.S_mo_270860.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. compute M v entrywise; the second entry uses lam^2 = -ab and I^2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  intro v
  refine ⟨?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [v] at h0
    exact ha h0
  · ext i
    fin_cases i <;>
      simp [v, OMA.S_mo_270860.M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      first
        | ring1
        | linear_combination (-1 : ℂ) * hlam
        | linear_combination (-1 : ℂ) * hlam + ((a : ℂ) * b) * Complex.I_sq
