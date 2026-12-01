import OMAStatements.S_mo_211839

-- Problem: mo-211839
-- Upstream: formal-conjectures statements/mo-211839.lean (declaration OMA.S_mo_211839.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. u = (0, 1, 0, -c/a), v = (0, 0, a, b).
-/

theorem OMA.solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha hb hc
  refine ⟨![0, 1, 0, -c / a], ![0, 0, a, b], fun s t h => ⟨by simpa using h 1, by simpa [ha] using h 2⟩,
    by simp, by simp, by simp, by simp, by simp, ?_⟩
  first | (simp; field_simp) | simp | field_simp
