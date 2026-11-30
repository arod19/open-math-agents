import OMAStatements.S_mo_158836

-- Problem: mo-158836
-- Upstream: formal-conjectures statements/mo-158836.lean (declaration OMA.S_mo_158836.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the trace of K over itself is the identity, so the condition is x = 0 and x^k = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  simp only [Algebra.trace_self_apply]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, zero_pow (by omega)⟩
