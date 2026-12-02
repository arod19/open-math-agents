import OMAStatements.S_mo_211790

-- Problem: mo-211790
-- Upstream: formal-conjectures statements/mo-211790.lean (declaration OMA.S_mo_211790.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 0 <= x_i <= 1 gives sum x_i >= sum x_i^2 = 1, so sum w_i x_i >= m sum x_i >= m; equality at e_{i0}.
-/

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hw hmin
  refine ⟨fun x hx hs => ?_, ⟨Pi.single i₀ 1, fun i => ?_, ?_, ?_⟩⟩
  · have hle : ∀ i, x i ≤ 1 := fun i => by
      have : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
        Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [hx i]
    have h1 : 1 ≤ ∑ i, x i := by
      rw [← hs]; exact Finset.sum_le_sum fun i _ => by nlinarith [hx i, hle i]
    calc m ≤ m * ∑ i, x i := by nlinarith
      _ = ∑ i, m * x i := by rw [Finset.mul_sum]
      _ ≤ ∑ i, w i * x i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmin i) (hx i)
  · by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  · simp [Pi.single_apply, ite_pow]
  · simp [Pi.single_apply, hw]
