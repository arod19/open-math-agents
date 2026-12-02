import OMAStatements.S_mo_352785

-- Problem: mo-352785
-- Upstream: formal-conjectures statements/mo-352785.lean (declaration OMA.S_mo_352785.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. linear arithmetic; witnesses (0,1,3) and (0,2,3).
-/

theorem OMA.solution : type_of% @OMA.S_mo_352785.main := by
  refine ⟨fun a b c h1 h2 h3 => ⟨by linarith, by linarith, lt_or_gt_of_ne h3⟩,
    ⟨0, 1, 3, by norm_num⟩, ⟨0, 2, 3, by norm_num⟩⟩
