import OMAStatements.S_mo_250330

-- Problem: mo-250330
-- Upstream: formal-conjectures statements/mo-250330.lean (declaration OMA.S_mo_250330.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The three quadrics are identities in t (ring); injectivity from the first coordinate; the linear relation from three evaluation points.
-/

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, fun t t' h => ?_, fun a b c h => ?_⟩
  · simp [OMA.S_mo_250330.Q₁] <;> ring
  · simp [OMA.S_mo_250330.Q₂] <;> ring
  · simp [OMA.S_mo_250330.Q₃] <;> ring
  · have h1 := congrFun h 1
    simpa using h1
  · have h1 := h ![1, 0, 1, 0]
    have h2 := h ![1, 0, 0, 1]
    have h3 := h ![0, 0, 1, 0]
    simp [OMA.S_mo_250330.Q₁, OMA.S_mo_250330.Q₂, OMA.S_mo_250330.Q₃] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · first | linear_combination h1 + h3 | linear_combination h1 - h3 | (rw [h3] at h1; linear_combination h1)
    · first | linear_combination h2 | exact h2
    · first | linear_combination h3 | linear_combination -h3 | exact h3
