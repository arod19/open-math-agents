import OMAStatements.S_mo_357854

-- Problem: mo-357854
-- Upstream: formal-conjectures statements/mo-357854.lean (declaration OMA.S_mo_357854.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. sigma commutes with d and d^2 = 0; ring-hom properties of sigma.
-/

theorem OMA.solution : type_of% @OMA.S_mo_357854.main := by
  intro R _ σ d hc hdd
  refine ⟨fun x => ?_, fun a b k h => ?_⟩
  · simp only [OMA.S_mo_357854.twist]
    rw [hc, hdd, map_zero, map_zero]
  · simp only [OMA.S_mo_357854.twist]
    rw [h, map_add, map_mul, map_zsmul, map_mul]
