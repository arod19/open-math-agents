import OMAStatements.S_mo_397881

-- Problem: mo-397881
-- Upstream: formal-conjectures statements/mo-397881.lean (declaration OMA.S_mo_397881.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. For a cone, convexity is closure under addition (scale by 2 or by a, b).
-/

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hS
  constructor
  · intro hc x hx y hy
    have hm := hc hx hy (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
    have h2 := hS 2 (by norm_num) _ hm
    rwa [smul_add, smul_smul, smul_smul, show (2:ℝ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at h2
  · intro hadd
    exact fun x hx y hy a b ha hb _ => hadd _ (hS a ha x hx) _ (hS b hb y hy)
