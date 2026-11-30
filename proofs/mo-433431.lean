import OMAStatements.S_mo_433431

-- Problem: mo-433431
-- Upstream: formal-conjectures statements/mo-433431.lean (declaration OMA.S_mo_433431.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = 0 in ZMod 2 iff 2 divides x; 2 * 0 = 2 * 1 in ZMod 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_433431.main := by
  refine ⟨fun a b h => by simpa using h, fun x => ?_, fun h => absurd (@h 0 1 (by decide)) (by decide)⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [hy]; norm_num⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by rw [hy]; norm_num⟩
