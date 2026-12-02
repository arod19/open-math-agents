import OMAStatements.S_mo_379086

-- Problem: mo-379086
-- Upstream: formal-conjectures statements/mo-379086.lean (declaration OMA.S_mo_379086.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sum_{i<=m} i = m(m+1)/2; then k(k+1) > n(n-1) >= n(n+1)/2 for n >= 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_379086.main := by
  intro n k hn hk hd
  have hs : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), (i : ℝ)) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp only [hs] at hd ⊢
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith
