import OMAStatements.S_arxiv_2607_09937

-- Problem: arxiv-2607.09937
-- Upstream: formal-conjectures statements/arxiv-2607.09937.lean (declaration OMA.S_arxiv_2607_09937.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. odd + odd is even; an even e in S gives 1 + (e - 1) = e in S.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_09937.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [OMA.S_arxiv_2607_09937.odds, Set.mem_ofPred_eq] at hx
    omega
  · intro x hx y hy
    simp only [OMA.S_arxiv_2607_09937.odds, Set.mem_ofPred_eq] at hx hy ⊢
    rw [Nat.mul_mod, hx, hy]
  · intro x hx y hy
    simp only [OMA.S_arxiv_2607_09937.odds, Set.mem_ofPred_eq] at hx hy ⊢
    omega
  · intro S hS hsub
    ext e
    constructor
    · intro he
      simp only [OMA.S_arxiv_2607_09937.odds, Set.mem_ofPred_eq]
      by_contra hodd
      have hpos := hS.1 e he
      have h1 : 1 ∈ S := hsub (by simp [OMA.S_arxiv_2607_09937.odds])
      have h2 : e - 1 ∈ S := hsub (by simp only [OMA.S_arxiv_2607_09937.odds, Set.mem_ofPred_eq]; omega)
      exact hS.2.2 1 h1 (e - 1) h2 (by rw [show 1 + (e - 1) = e by omega]; exact he)
    · intro he
      exact hsub he
