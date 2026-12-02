import OMAStatements.S_mo_183138

-- Problem: mo-183138
-- Upstream: formal-conjectures statements/mo-183138.lean (declaration OMA.S_mo_183138.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (n+1) s_n <= sum_{k<=n} s_k <= sum s (antitone, nonnegative).
-/

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs h0 hanti n
  rw [le_div_iff₀ (by positivity)]
  have h1 : ∑ k ∈ Finset.range (n + 1), s k ≤ ∑' k, s k :=
    hs.sum_le_tsum (Finset.range (n + 1)) (fun k _ => h0 k)
  have h2 : ∑ k ∈ Finset.range (n + 1), s n ≤ ∑ k ∈ Finset.range (n + 1), s k :=
    Finset.sum_le_sum fun k hk => hanti (by simp at hk; omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  push_cast at h2
  linarith
