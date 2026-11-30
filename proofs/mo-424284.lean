import OMAStatements.S_mo_424284

-- Problem: mo-424284
-- Upstream: formal-conjectures statements/mo-424284.lean (declaration OMA.S_mo_424284.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each inner sum is a shifted copy of the full sum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h : ∀ m : ZMod 3, ∑ n : ZMod 3, f (m + n) = ∑ n : ZMod 3, f n := fun m =>
    Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
  simp_rw [← Finset.mul_sum, h, sq, Finset.sum_mul]
