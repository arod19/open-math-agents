import OMAStatements.S_mo_236278

-- Problem: mo-236278
-- Upstream: formal-conjectures statements/mo-236278.lean (declaration OMA.S_mo_236278.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. n > C / t, then exp x >= x + 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have h1 : C < ((n : ℝ) + 1) * t := by
    rw [div_lt_iff₀ ht] at hn
    nlinarith
  linarith [Real.add_one_le_exp (((n : ℝ) + 1) * t)]
