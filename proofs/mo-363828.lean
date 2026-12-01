import OMAStatements.S_mo_363828

-- Problem: mo-363828
-- Upstream: formal-conjectures statements/mo-363828.lean (declaration OMA.S_mo_363828.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Archimedean property against 1 / normSq x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_363828.main := by
  intro x h
  by_contra hx
  have hp : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / Complex.normSq x)
  have h1 := h n
  rw [div_lt_iff₀ hp] at hn
  linarith
