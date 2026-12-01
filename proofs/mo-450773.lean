import OMAStatements.S_mo_450773

-- Problem: mo-450773
-- Upstream: formal-conjectures statements/mo-450773.lean (declaration OMA.S_mo_450773.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. b x /= 0 and c y /= 0 by injectivity, so each map is a composition of bijections a, left/right multiplication, b or c.
-/

theorem OMA.solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hl hr
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have hbx : b x ≠ 0 := by
      intro h; apply hx; exact b.injective (h.trans (map_zero b).symm)
    exact a.bijective.comp ((hl _ hbx).comp c.bijective)
  · have hcy : c y ≠ 0 := by
      intro h; apply hy; exact c.injective (h.trans (map_zero c).symm)
    exact a.bijective.comp ((hr _ hcy).comp b.bijective)
