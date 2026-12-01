import OMAStatements.S_mo_237098

-- Problem: mo-237098
-- Upstream: formal-conjectures statements/mo-237098.lean (declaration OMA.S_mo_237098.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. ratio n = ((t^2 - 1)/(2t)) with t = n + 3 >= 3; cross-multiplied differences are positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  refine ⟨fun t => by ring, fun n => ?_, ?_, ?_⟩
  · have hn : (0:ℚ) ≤ n := Nat.cast_nonneg n
    unfold OMA.S_mo_237098.ratio
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · apply strictMono_nat_of_lt_succ
    intro n
    have hn : (0:ℚ) ≤ n := Nat.cast_nonneg n
    unfold OMA.S_mo_237098.ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (n:ℚ)]
  · apply Set.infinite_range_of_injective
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    have hn : (0:ℚ) ≤ n := Nat.cast_nonneg n
    unfold OMA.S_mo_237098.ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (n:ℚ)]
