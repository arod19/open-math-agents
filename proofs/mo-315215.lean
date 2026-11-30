import OMAStatements.S_mo_315215

-- Problem: mo-315215
-- Upstream: formal-conjectures statements/mo-315215.lean (declaration OMA.S_mo_315215.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. VAW VBW = V(AB)W since WV = 1; conjugate back with W and V.
-/

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W h1 h2
  have hc : ∀ X : Matrix (Fin n) (Fin n) ℂ, W * (V * X) = X := fun X => by
    rw [← mul_assoc, h2, one_mul]
  constructor
  · intro h
    have h' := congrArg (fun M => W * M * V) h
    simp only [mul_assoc, hc, h2, mul_one] at h'
    exact h'
  · intro h
    simp only [mul_assoc, hc]
    rw [← mul_assoc A B W, h, mul_assoc]
