import OMAStatements.S_mo_123940

-- Problem: mo-123940
-- Upstream: formal-conjectures statements/mo-123940.lean (declaration OMA.S_mo_123940.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. an additive map of Z/2 vector spaces is Z/2-linear (AddMonoidHom.toZModLinearMap).
-/

theorem OMA.solution : type_of% @OMA.S_mo_123940.main := by
  intro n f hf hadd
  let g : (Fin n → ZMod 2) →+ (Fin n → ZMod 2) := AddMonoidHom.mk' f hadd
  exact ⟨LinearEquiv.ofBijective (AddMonoidHom.toZModLinearMap 2 g) hf, fun x => rfl⟩
