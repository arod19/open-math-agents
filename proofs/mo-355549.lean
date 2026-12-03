import OMAStatements.S_mo_355549

-- Problem: mo-355549
-- Upstream: formal-conjectures statements/mo-355549.lean (declaration OMA.S_mo_355549.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Fundamental theorem of calculus for a continuous integrand, negated.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355549.main := by
  intro h hh x
  exact (hh.integral_hasStrictDerivAt 0 x).hasDerivAt.neg
