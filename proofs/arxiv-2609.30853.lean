import OMAStatements.S_arxiv_2609_30853

-- Problem: arxiv-2609.30853
-- Upstream: formal-conjectures statements/arxiv-2609.30853.lean (declaration OMA.S_arxiv_2609_30853.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. induction: e_(n+1) <= 4 e_n^2 <= e_n / 2 while e_n <= 2^-20.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he he0 hrec
  have hsm : (2 : ℝ) ^ (-20 : ℤ) ≤ 1 / 8 := by norm_num
  have key : ∀ n, e n ≤ (1 / 2 : ℝ) ^ n * e 0 ∧ e n ≤ 1 / 8 := by
    intro n
    induction n with
    | zero => exact ⟨by simp, he0.trans hsm⟩
    | succ n ih =>
      have hsmall : 4 * e n ≤ 1 / 2 := by linarith [ih.2]
      have h2 : e (n + 1) ≤ 1 / 2 * e n := by
        have := hrec n
        nlinarith [mul_le_mul_of_nonneg_right hsmall (he n)]
      constructor
      · rw [pow_succ]; nlinarith [ih.1, he n]
      · linarith [ih.2, he n]
  exact fun n => (key n).1
