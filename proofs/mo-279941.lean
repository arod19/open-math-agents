import OMAStatements.S_mo_279941

-- Problem: mo-279941
-- Upstream: formal-conjectures statements/mo-279941.lean (declaration OMA.S_mo_279941.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. F(P + tQ) = (1 - t) F P + t F(P + Q) + (t^2 - t) F Q.
-/

theorem OMA.solution : type_of% @OMA.S_mo_279941.main := by
  intro P Q
  dsimp only
  intro hP hQ hPQ t
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hPQ ⊢
  linear_combination (1 - t) * hP + t * hPQ + (t ^ 2 - t) * hQ
