import OMAStatements.S_mo_231095

-- Problem: mo-231095
-- Upstream: formal-conjectures statements/mo-231095.lean (declaration OMA.S_mo_231095.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det(AB) = det A det B, |.|^c is multiplicative; det(k A) = k^n det A with k = |det A|^c > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA hB
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), smul_mul_smul_comm, mul_smul]
  · rw [Matrix.det_smul]
    have : 0 < |A.det| ^ c := Real.rpow_pos_of_pos (abs_pos.mpr hA) c
    exact mul_ne_zero (pow_ne_zero _ this.ne') hA
