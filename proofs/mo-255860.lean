import OMAStatements.S_mo_255860

-- Problem: mo-255860
-- Upstream: formal-conjectures statements/mo-255860.lean (declaration OMA.S_mo_255860.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the (0,0) entry of (Z+Z^T)/2 is Z 0 0 = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255860.main := by
  intro d Z h
  have e : ((Z + Z.transpose) 0 0) / 2 = 1 := by
    rw [Matrix.add_apply, Matrix.transpose_apply, h]; norm_num
  exact ⟨e, fun hall => by have := hall 0; rw [e] at this; norm_num at this⟩
