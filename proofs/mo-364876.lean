import OMAStatements.S_mo_364876

-- Problem: mo-364876
-- Upstream: formal-conjectures statements/mo-364876.lean (declaration OMA.S_mo_364876.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Markov's inequality on a finite space.
-/

theorem OMA.solution : type_of% @OMA.S_mo_364876.main := by
  intro Ω _ _ p X t hp hX ht
  rw [Finset.mul_sum]
  calc ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), t * p i
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), p i * X i :=
        Finset.sum_le_sum (fun i hi => by
          rw [Finset.mem_filter] at hi
          nlinarith [hp i, hi.2])
    _ ≤ ∑ i, p i * X i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => mul_nonneg (hp i) (hX i))
