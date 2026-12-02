import OMAStatements.S_mo_265658

-- Problem: mo-265658
-- Upstream: formal-conjectures statements/mo-265658.lean (declaration OMA.S_mo_265658.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. (k+1)^2.81 >= (k+1)^2 > 2k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265658.main := by
  intro k hk
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : ((k : ℝ) + 1) ^ (2 : ℝ) ≤ ((k : ℝ) + 1) ^ ((281 : ℝ) / 100) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [Real.rpow_two] at h1
  nlinarith
