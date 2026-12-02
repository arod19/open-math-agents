import OMAStatements.S_arxiv_2611_15992

-- Problem: arxiv-2611.15992
-- Upstream: formal-conjectures statements/arxiv-2611.15992.lean (declaration OMA.S_arxiv_2611_15992.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite Boolean check over 64 cases.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_15992.main := by
  intro a0 a1 a2 b0 b1 b2
  dsimp only
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> decide
