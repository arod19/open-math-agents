import OMAStatements.S_mo_365299

-- Problem: mo-365299
-- Upstream: formal-conjectures statements/mo-365299.lean (declaration OMA.S_mo_365299.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The left side is ((a^2+b^2) - (c^2+d^2))^2/2 + (ad-bc)^2 by Lagrange's identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_365299.main := by
  intro a b c d hu hv
  linear_combination (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * hu - (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2 * hv
