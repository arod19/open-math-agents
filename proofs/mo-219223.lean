import OMAStatements.S_mo_219223

-- Problem: mo-219223
-- Upstream: formal-conjectures statements/mo-219223.lean (declaration OMA.S_mo_219223.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The point (0, eps) is in config 0 but not in config eps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_219223.main := by
  intro ε hε
  rw [Set.ssubset_def]
  refine ⟨fun x hx i j hij => lt_trans hε (hx i j hij), fun hsub => ?_⟩
  have hx : (![0, ε] : Fin 2 → ℝ) ∈ OMA.S_mo_219223.config 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.dist_eq, abs_of_pos hε]
  have h := hsub hx 0 1 (by decide)
  simp [Real.dist_eq, abs_of_pos hε] at h
