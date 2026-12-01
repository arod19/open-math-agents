import OMAStatements.S_mo_423520

-- Problem: mo-423520
-- Upstream: formal-conjectures statements/mo-423520.lean (declaration OMA.S_mo_423520.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each sign change squares to 1, so linear_combination with a^2 = 1 gives both the equations and the involution laws; the witness is numerals.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423520.main := by
  intro x y z w t s a b c ha hb hc h1 h2 h3
  refine ⟨⟨by linear_combination h1 - w ^ 2 * ha, by linear_combination h2 - t ^ 2 * hb,
    by linear_combination h3 - s ^ 2 * hc⟩, by linear_combination w * ha, by linear_combination t * hb,
    by linear_combination s * hc, by norm_num, by norm_num, by norm_num, by norm_num⟩
