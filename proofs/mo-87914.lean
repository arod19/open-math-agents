import OMAStatements.S_mo_87914

-- Problem: mo-87914
-- Upstream: formal-conjectures statements/mo-87914.lean (declaration OMA.S_mo_87914.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f - g^2 = h^2 and sqrt (h^2) = |h|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_87914.main := by
  intro f g h hf
  subst hf
  refine ⟨by positivity, by nlinarith [sq_nonneg h], ?_⟩
  rw [show g ^ 2 + h ^ 2 - g ^ 2 = h ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total 0 h with hh | hh
  · left
    rw [abs_of_nonneg hh]
  · right
    rw [abs_of_nonpos hh]
    ring
