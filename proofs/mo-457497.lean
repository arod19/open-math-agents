import OMAStatements.S_mo_457497

-- Problem: mo-457497
-- Upstream: formal-conjectures statements/mo-457497.lean (declaration OMA.S_mo_457497.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. decide over all 16 codes, with a Decidable instance for valid.
-/

namespace OMA.P_mo_457497

instance instValid (s : Finset (Fin 2 → Bool)) : Decidable (OMA.S_mo_457497.valid s) := by
  unfold OMA.S_mo_457497.valid OMA.S_mo_457497.distance
  infer_instance

end OMA.P_mo_457497

theorem OMA.solution : type_of% @OMA.S_mo_457497.main := by
  decide
