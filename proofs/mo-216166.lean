import OMAStatements.S_mo_216166

-- Problem: mo-216166
-- Upstream: formal-conjectures statements/mo-216166.lean (declaration OMA.S_mo_216166.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivatives of 1, X and X^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := by
  dsimp only
  refine ⟨by simp, ?_, ?_⟩
  · simp
    ring
  · simp
    norm_num
