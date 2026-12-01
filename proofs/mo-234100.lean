import OMAStatements.S_mo_234100

-- Problem: mo-234100
-- Upstream: formal-conjectures statements/mo-234100.lean (declaration OMA.S_mo_234100.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. No positive a < p is divisible by p; ZMod p is nontrivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  refine ⟨fun B hB ⟨a, ha1, haB, ha⟩ => ?_, ZMod.natCast_self p, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at ha
    have := Nat.le_of_dvd (by omega) ha
    omega
  · haveI : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero
