import OMAStatements.S_mo_456891

-- Problem: mo-456891
-- Upstream: formal-conjectures statements/mo-456891.lean (declaration OMA.S_mo_456891.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each inner sum is a translate of the full sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, ∑ y : G, f (x + y) = ∑ z : G, f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
