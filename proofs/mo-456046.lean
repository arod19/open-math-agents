import OMAStatements.S_mo_456046

-- Problem: mo-456046
-- Upstream: formal-conjectures statements/mo-456046.lean (declaration OMA.S_mo_456046.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Anticommutation flips the eigenvalue; J x = i x forces x = -x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456046.main := by
  intro n I J hIJ x hx
  have h1 : I (J x) = (-Complex.I) • J x := by rw [hIJ, hx, map_smul, neg_smul]
  refine ⟨h1, fun hj => ?_⟩
  have h2 : I (J x) = -x := by rw [hj, map_smul, hx, smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [h1, hj, smul_smul] at h2
  have e : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [e, one_smul] at h2
  funext i
  have hi := congrFun h2 i
  simp only [Pi.neg_apply] at hi
  simp only [Pi.zero_apply]
  linear_combination hi / 2
