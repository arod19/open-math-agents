import OMAStatements.S_arxiv_2610_36727

-- Problem: arxiv-2610.36727
-- Upstream: formal-conjectures statements/arxiv-2610.36727.lean (declaration OMA.S_arxiv_2610_36727.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. FiniteField.pow_card.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_36727.main := fun _ _ _ a => FiniteField.pow_card a
