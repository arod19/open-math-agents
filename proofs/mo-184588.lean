import OMAStatements.S_mo_184588

-- Problem: mo-184588
-- Upstream: formal-conjectures statements/mo-184588.lean (declaration OMA.S_mo_184588.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. t = min(eps/2, 1/(|x|+1)); then t|x| <= |x|/(|x|+1) <= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_184588.main := by
  intro E _ _ x ε hε
  have hx := norm_nonneg x
  have hpos : 0 < min (ε / 2) (1 / (‖x‖ + 1)) := lt_min (by linarith) (by positivity)
  refine ⟨min (ε / 2) (1 / (‖x‖ + 1)), hpos, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg hpos.le]
  calc min (ε / 2) (1 / (‖x‖ + 1)) * ‖x‖ ≤ 1 / (‖x‖ + 1) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hx
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
