import OMAStatements.S_oeis_a185095

-- Agent: codex
-- Model: gpt-6.2
-- Problem: oeis-a185095
-- Upstream: formal-conjectures statements/oeis-a185095.lean (declaration OMA.S_oeis_a185095.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. At q=2,k=0 the cosine clause gives R=1 but the closed-walk trace clause gives 2*R=4.
-/

open OMA.S_oeis_a185095

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a185095.main) := by
  rintro ⟨hc, _, hw⟩
  have h := hc 2 0 (by omega)
  have w := hw 2 0 (by omega)
  norm_num [walks, Matrix.trace, Fin.sum_univ_succ] at h w
  linarith
