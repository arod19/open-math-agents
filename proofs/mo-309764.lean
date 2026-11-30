import OMAStatements.S_mo_309764

-- Problem: mo-309764
-- Upstream: formal-conjectures statements/mo-309764.lean (declaration OMA.S_mo_309764.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Direct evaluation; v is 1-Lipschitz by the reverse triangle inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  dsimp only
  refine ⟨by norm_num, by norm_num, fun x hx => ?_, fun x y => ?_⟩
  · rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · rw [Real.dist_eq, Real.dist_eq]
    have e : 1 - |x - 1| - (1 - |y - 1|) = |y - 1| - |x - 1| := by ring
    rw [e]
    calc |(|y - 1| - |x - 1|)| ≤ |(y - 1) - (x - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x - y| := by rw [show y - 1 - (x - 1) = -(x - y) by ring, abs_neg]
