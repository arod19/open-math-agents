import OMAStatements.S_mo_231933

-- Problem: mo-231933
-- Upstream: formal-conjectures statements/mo-231933.lean (declaration OMA.S_mo_231933.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. charge m = 1 - 6/(m(m+1)) with m(m+1) >= 6 increasing; 6/(m(m+1)) -> 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231933.main := by
  unfold OMA.S_mo_231933.charge
  refine ⟨by norm_num, fun m hm => ?_, ?_⟩
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 0 < (m : ℝ) * (m + 1) := by positivity
    push_cast
    refine ⟨?_, ?_, ?_⟩
    · rw [sub_nonneg, div_le_one hp]; nlinarith
    · have : 6 / (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) < 6 / ((m : ℝ) * (m + 1)) :=
        div_lt_div_of_pos_left (by norm_num) hp (by nlinarith)
      linarith
    · have : 0 < 6 / ((m : ℝ) * (m + 1)) := by positivity
      linarith
  · have h : Filter.Tendsto (fun m : ℕ => 6 / ((m : ℝ) * ((m : ℝ) + 1))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (m : ℝ) * ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      exact h1.const_div_atTop 6
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
