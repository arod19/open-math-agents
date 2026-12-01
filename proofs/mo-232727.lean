import OMAStatements.S_mo_232727

-- Problem: mo-232727
-- Upstream: formal-conjectures statements/mo-232727.lean (declaration OMA.S_mo_232727.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Substitute dx and clear denominators.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232727.main := by
  intro h x y a dx hh hx hdx
  subst hdx
  constructor
  · field_simp
    ring
  · field_simp
    ring
