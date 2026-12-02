import OMAStatements.S_arxiv_2611_16243

-- Problem: arxiv-2611.16243
-- Upstream: formal-conjectures statements/arxiv-2611.16243.lean (declaration OMA.S_arxiv_2611_16243.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. map the R-path from x to a x through the graph hom a: a B-path from a x to a(a x) = x.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_16243.main := by
  intro V R B a ha hcolor x hpath
  let f : R →g B := ⟨a, fun h => hcolor h⟩
  have h2 : B.Reachable (a x) (a (a x)) := hpath.map f
  rw [ha x] at h2
  exact h2.symm
