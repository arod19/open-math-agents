import OMAStatements.S_arxiv_2610_22550

-- Problem: arxiv-2610.22550
-- Upstream: formal-conjectures statements/arxiv-2610.22550.lean (declaration OMA.S_arxiv_2610_22550.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the affine map keeps the mean (sum w = 1) and scales deviations by t.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  have key : ∀ M : ℝ, (∑ i, w i * (M + t * (x i - M))) = M + t * ((∑ i, w i * x i) - M) := by
    intro M
    have e : ∀ i, w i * (M + t * (x i - M)) = M * w i + t * (w i * x i) - t * M * w i :=
      fun i => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    ring
  have hy : OMA.S_arxiv_2610_22550.mean w
      (fun i => OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x)) =
      OMA.S_arxiv_2610_22550.mean w x := by
    show (∑ i, w i * (OMA.S_arxiv_2610_22550.mean w x + t * (x i - OMA.S_arxiv_2610_22550.mean w x))) = _
    rw [key]
    unfold OMA.S_arxiv_2610_22550.mean
    ring
  unfold OMA.S_arxiv_2610_22550.variance
  rw [hy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
