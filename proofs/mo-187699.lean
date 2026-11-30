import OMAStatements.S_mo_187699

-- Problem: mo-187699
-- Upstream: formal-conjectures statements/mo-187699.lean (declaration OMA.S_mo_187699.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. prime divisor dichotomy and case split on b in a + p*b = p
-/

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rcases b with _ | b
    · left; exact ⟨by omega, rfl⟩
    · have hp2 : 2 ≤ p := hp.two_le
      have hb0 : b = 0 := by nlinarith
      subst hb0
      right; exact ⟨by omega, rfl⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
