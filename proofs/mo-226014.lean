import OMAStatements.S_mo_226014

-- Problem: mo-226014
-- Upstream: formal-conjectures statements/mo-226014.lean (declaration OMA.S_mo_226014.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. every term is at least 1: sqrt(n/j) >= 1 and cosh >= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226014.main := by
  intro n z c
  have hs : (n : ℝ) = ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) := by simp
  refine hs.le.trans (Finset.sum_le_sum fun j hj => ?_)
  rw [Finset.mem_Icc] at hj
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj.1
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.2
  have h1 : 1 ≤ Real.sqrt ((n : ℝ) / j) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hj0]; linarith)
  have h2 : 1 ≤ Real.cosh (z * Real.log ((n : ℝ) / j) - c) := Real.one_le_cosh _
  nlinarith
