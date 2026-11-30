import OMAStatements.S_mo_356329

-- Problem: mo-356329
-- Upstream: formal-conjectures statements/mo-356329.lean (declaration OMA.S_mo_356329.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand; the differences are (d-a)(c-b)... products of nonnegative gaps.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356329.main := by
  intro a b c d h1 h2 h3
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr (h2.trans h3)) (sub_nonneg.mpr (h1.trans h2))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h1)]
