import OMAStatements.S_mo_252973

-- Problem: mo-252973
-- Upstream: formal-conjectures statements/mo-252973.lean (declaration OMA.S_mo_252973.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. take r = y1 / x1 in the field ZMod p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_252973.main := by
  intro p hp x1 x2 y1 y2 hx
  haveI := Fact.mk hp
  constructor
  · rintro ⟨r, rfl, rfl⟩
    ring
  · intro h
    refine ⟨y1 / x1, div_mul_cancel₀ y1 hx, ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination h
