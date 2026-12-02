import OMAStatements.S_mo_368178

-- Problem: mo-368178
-- Upstream: formal-conjectures statements/mo-368178.lean (declaration OMA.S_mo_368178.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. each edge is counted once with i < j and once with j < i; swap the double sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368178.main := by
  intro n G _
  have e1 : ∀ i j : Fin n, (if G.Adj i j then 1 else 0 : ℕ) =
      (if G.Adj i j ∧ i < j then 1 else 0) + (if G.Adj j i ∧ j < i then 1 else 0) := by
    intro i j
    by_cases h : G.Adj i j
    · have hne := G.ne_of_adj h
      rcases lt_or_gt_of_ne hne with hl | hl
      · simp [h, hl, lt_asymm hl]
      · simp [h, h.symm, hl, lt_asymm hl]
    · have h' : ¬ G.Adj j i := fun h' => h h'.symm
      simp [h, h']
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if G.Adj j i ∧ j < i then 1 else 0 : ℕ) =
      ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j ∧ i < j then 1 else 0 := Finset.sum_comm
  simp_rw [e1, Finset.sum_add_distrib]
  rw [hswap]
  ring
