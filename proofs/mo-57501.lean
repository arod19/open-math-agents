import OMAStatements.S_mo_57501

-- Problem: mo-57501
-- Upstream: formal-conjectures statements/mo-57501.lean (declaration OMA.S_mo_57501.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. q = qi^2 = -1 from the last equation, but the first forces q = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, h2, h3⟩
  simp only [one_mul] at h3
  have e1 := congrArg (fun r : Quaternion ℚ => r.re) h1
  have e3 := congrArg (fun r : Quaternion ℚ => r.re) h3
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at e1 e3
  simp only [OMA.S_mo_57501.qi, OMA.S_mo_57501.qj] at e1 e3
  norm_num at e1 e3
  linarith
