import OMAStatements.S_mo_424042

-- Problem: mo-424042
-- Upstream: formal-conjectures statements/mo-424042.lean (declaration OMA.S_mo_424042.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Sum of the three squared differences equals 3 * 3 - 9 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw h9
  have e : ∀ i, (u i - v i) ^ 2 + (v i - w i) ^ 2 + (u i - w i) ^ 2 =
      3 * u i ^ 2 + 3 * v i ^ 2 + 3 * w i ^ 2 - (u i + v i + w i) ^ 2 := fun i => by ring
  have key : ∑ i, ((u i - v i) ^ 2 + (v i - w i) ^ 2 + (u i - w i) ^ 2) = 0 := by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv, hw, h9]
    norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp key
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := hz i (Finset.mem_univ i)
    have h1 : (u i - v i) ^ 2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    linarith [eq_zero_of_pow_eq_zero h1]
  · have := hz i (Finset.mem_univ i)
    have h1 : (v i - w i) ^ 2 = 0 := by
      linarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (u i - w i)]
    linarith [eq_zero_of_pow_eq_zero h1]
