import OMAStatements.S_arxiv_2611_25266

-- Problem: arxiv-2611.25266
-- Upstream: formal-conjectures statements/arxiv-2611.25266.lean (declaration OMA.S_arxiv_2611_25266.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. two-step induction; the leftover is 2 X^(n+2), which is 0 over ZMod 2.
-/

namespace OMA.P_arxiv_2611_25266

open Polynomial

theorem two_zero : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero

theorem pair (n : ℕ) :
    ((OMA.S_arxiv_2611_25266.fibPoly n).comp (X + X ^ 2) = (1 + X) ^ (n + 1) + X ^ (n + 1)) ∧
    ((OMA.S_arxiv_2611_25266.fibPoly (n + 1)).comp (X + X ^ 2) = (1 + X) ^ (n + 2) + X ^ (n + 2)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [show OMA.S_arxiv_2611_25266.fibPoly 0 = 1 from rfl, one_comp]
      linear_combination (-X) * two_zero
    · rw [show OMA.S_arxiv_2611_25266.fibPoly (0 + 1) = 1 from rfl, one_comp]
      linear_combination (-(X + X ^ 2)) * two_zero
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show OMA.S_arxiv_2611_25266.fibPoly (n + 1 + 1) =
        OMA.S_arxiv_2611_25266.fibPoly (n + 1) + X * OMA.S_arxiv_2611_25266.fibPoly n from rfl,
      add_comp, mul_comp, X_comp]
    linear_combination ih.2 + (X + X ^ 2) * ih.1 + X ^ (n + 2) * two_zero

end OMA.P_arxiv_2611_25266

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_25266.main := by
  intro k
  exact (OMA.P_arxiv_2611_25266.pair k).1
