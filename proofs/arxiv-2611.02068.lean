import OMAStatements.S_arxiv_2611_02068

-- Problem: arxiv-2611.02068
-- Upstream: formal-conjectures statements/arxiv-2611.02068.lean (declaration OMA.S_arxiv_2611_02068.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Q 0 = 0 by homogeneity; along t times x near 0 with t nonzero, 0 is at most t squared times Q x.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02068.main := by
  intro n Q hQ hmin x
  have h0 : Q 0 = 0 := by
    have h := hQ 0 0
    simpa using h
  have hc : Filter.Tendsto (fun t : ℝ => t • x) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    simpa using hcont.tendsto 0
  have hev : ∀ᶠ t : ℝ in nhds 0, Q 0 ≤ Q (t • x) := hc.eventually (p := fun y => Q 0 ≤ Q y) hmin
  have hev' : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, Q 0 ≤ Q (t • x) := nhdsWithin_le_nhds hev
  obtain ⟨t, ht, ht0⟩ := (hev'.and self_mem_nhdsWithin).exists
  rw [hQ, h0] at ht
  rw [h0]
  have htne : t ≠ 0 := ht0
  have hpos : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 htne))
  nlinarith
