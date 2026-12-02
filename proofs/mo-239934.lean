import OMAStatements.S_mo_239934

-- Problem: mo-239934
-- Upstream: formal-conjectures statements/mo-239934.lean (declaration OMA.S_mo_239934.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if some a_i != 0 then x = -b_i/a_i lies in K; otherwise all b_i = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239934.main := by
  intro K L _ _ _ n a b x h
  by_cases hex : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := hex
    refine ⟨-b i / a i, fun j => ?_⟩
    apply (algebraMap K L).injective
    have hai : algebraMap K L (a i) ≠ 0 := (map_ne_zero _).mpr hi
    have hxi : x = algebraMap K L (-b i / a i) := by
      rw [map_div₀, map_neg, eq_div_iff hai]
      linear_combination h i
    rw [map_add, map_mul, ← hxi, map_zero]
    exact h j
  · simp only [not_exists, not_not] at hex
    refine ⟨0, fun i => ?_⟩
    have := h i
    rw [hex i, map_zero, zero_mul, zero_add] at this
    rw [hex i, zero_mul, zero_add]
    exact (map_eq_zero _).mp this
