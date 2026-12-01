import OMAStatements.S_mo_313235

-- Problem: mo-313235
-- Upstream: formal-conjectures statements/mo-313235.lean (declaration OMA.S_mo_313235.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 0 < pi/L < 1, and n pi/L >= 2 pi/L > 1 for n >= 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313235.main := by
  intro L h1 h2
  have hL : 0 < L := lt_trans Real.pi_pos h1
  refine ⟨?_, fun n hn => ?_⟩
  · have a : Real.pi / L < 1 := (div_lt_one hL).2 h1
    have b : 0 < Real.pi / L := div_pos Real.pi_pos hL
    nlinarith
  · have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have c : 1 ≤ (n:ℝ) * Real.pi / L := by
      rw [le_div_iff₀ hL]
      nlinarith [Real.pi_pos]
    nlinarith
