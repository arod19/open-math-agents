import OMAStatements.S_mo_428798

-- Problem: mo-428798
-- Upstream: formal-conjectures statements/mo-428798.lean (declaration OMA.S_mo_428798.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. unit-square vertices: explicit neighbours, and the cross product is nonzero for any three distinct vertices (finite check).
-/

theorem OMA.solution : type_of% @OMA.S_mo_428798.main := by
  refine ⟨fun i => ?_, fun i j k hij hik hjk => ?_⟩
  · fin_cases i
    · exact ⟨⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by decide, by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py],
        by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py]⟩
    · exact ⟨⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by decide, by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py],
        by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py]⟩
    · exact ⟨⟨1, by norm_num⟩, ⟨3, by norm_num⟩, by decide, by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py],
        by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py]⟩
    · exact ⟨⟨0, by norm_num⟩, ⟨2, by norm_num⟩, by decide, by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py],
        by norm_num [OMA.S_mo_428798.unitDist, OMA.S_mo_428798.px, OMA.S_mo_428798.py]⟩
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp_all [OMA.S_mo_428798.cross, OMA.S_mo_428798.px, OMA.S_mo_428798.py] <;> norm_num
