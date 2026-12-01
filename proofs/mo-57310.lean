import OMAStatements.S_mo_57310

-- Problem: mo-57310
-- Upstream: formal-conjectures statements/mo-57310.lean (declaration OMA.S_mo_57310.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Compute on coordinates: a, b, ab have the stated orders; a b^2 is translation by (-1,-1), induction on n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_57310.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩ <;> simp [sq, Equiv.Perm.mul_apply, OMA.S_mo_57310.a]
  · ext ⟨x, y⟩ <;> simp [pow_succ, Equiv.Perm.mul_apply, OMA.S_mo_57310.b] <;> ring
  · ext ⟨x, y⟩ <;> simp [pow_succ, Equiv.Perm.mul_apply, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      ext <;> simp [sq, Equiv.Perm.mul_apply, OMA.S_mo_57310.a, OMA.S_mo_57310.b] <;> ring
