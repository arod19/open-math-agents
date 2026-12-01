import OMAStatements.S_mo_396068

-- Problem: mo-396068
-- Upstream: formal-conjectures statements/mo-396068.lean (declaration OMA.S_mo_396068.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |sum a X| <= sum |a| <= C since |X| <= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have hsum : Summable (fun i => |a i j * X i|) :=
    (hs j).of_nonneg_of_le (fun i => abs_nonneg _)
      (fun i => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX i))
  calc |∑' i, a i j * X i| ≤ ∑' i, |a i j * X i| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun i => a i j * X i)
          (by simpa [Real.norm_eq_abs] using hsum)
    _ ≤ ∑' i, |a i j| := Summable.tsum_le_tsum
        (fun i => by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hX i)) hsum (hs j)
    _ ≤ C := hC j
