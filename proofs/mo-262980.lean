import OMAStatements.S_mo_262980

-- Problem: mo-262980
-- Upstream: formal-conjectures statements/mo-262980.lean (declaration OMA.S_mo_262980.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. interpolate the two indicator values at x = -1 and x = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  intro a b
  refine ⟨((if 0 ≤ a * 1 + b then (1 : ℝ) else 0) - (if 0 ≤ a * -1 + b then (1 : ℝ) else 0)) / 2,
    ((if 0 ≤ a * 1 + b then (1 : ℝ) else 0) + (if 0 ≤ a * -1 + b then (1 : ℝ) else 0)) / 2, ?_⟩
  rintro x (rfl | rfl) <;> ring
