import OMAStatements.S_mo_235697

-- Problem: mo-235697
-- Upstream: formal-conjectures statements/mo-235697.lean (declaration OMA.S_mo_235697.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Numeric checks; the two bounds on c force r >= 10.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235697.main := by
  refine ⟨by norm_num, by norm_num, fun c r h1 h2 => ?_, by rw [abs_le]; norm_num, by rw [abs_le]; norm_num,
    by rw [abs_le]; norm_num, by norm_num⟩
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]
