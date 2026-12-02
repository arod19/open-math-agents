import OMAStatements.S_mo_320044

-- Problem: mo-320044
-- Upstream: formal-conjectures statements/mo-320044.lean (declaration OMA.S_mo_320044.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. integral_id and integral_pow on [0, pi/2].
-/

theorem OMA.solution : type_of% @OMA.S_mo_320044.main := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [integral_id]; field_simp; ring
  · rw [integral_pow]; field_simp; ring
