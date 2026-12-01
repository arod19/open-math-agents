import OMAStatements.S_mo_59807

-- Problem: mo-59807
-- Upstream: formal-conjectures statements/mo-59807.lean (declaration OMA.S_mo_59807.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Witness t = x0 - x1, and x = (t, 0, -t) for the converse; check each coordinate.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨fun x _ => ⟨x 0 - x 1, ?_⟩, fun t => ⟨![t, 0, -t], ?_, ?_⟩, ?_⟩
  · funext i; fin_cases i <;> simp <;> ring
  · simp
  · funext i; fin_cases i <;> simp <;> ring
  · intro h; have h0 := congrFun h 0; simp at h0
