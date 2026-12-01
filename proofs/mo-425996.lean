import OMAStatements.S_mo_425996

-- Problem: mo-425996
-- Upstream: formal-conjectures statements/mo-425996.lean (declaration OMA.S_mo_425996.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. chi t chi k = chi(k + t); reindex by k + t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  have h : ∀ k, χ t * (χ k * f (k + t)) = χ (k + t) * f (k + t) := fun k => by
    rw [hχ]
    ring
  simp_rw [h]
  exact Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
