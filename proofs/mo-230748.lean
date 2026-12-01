import OMAStatements.S_mo_230748

-- Problem: mo-230748
-- Upstream: formal-conjectures statements/mo-230748.lean (declaration OMA.S_mo_230748.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Evaluate at six points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_230748.main := by
  intro a b c d e f h
  have h00 := h 0 0
  have h10 := h 1 0
  have hm10 := h (-1) 0
  have h01 := h 0 1
  have h0m1 := h 0 (-1)
  have h11 := h 1 1
  norm_num at h00 h10 hm10 h01 h0m1 h11
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
