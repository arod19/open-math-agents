import OMAStatements.S_mo_194272

-- Problem: mo-194272
-- Upstream: formal-conjectures statements/mo-194272.lean (declaration OMA.S_mo_194272.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |v| = 1 gives v = 1 or -1; the interval has length max - min = |a+b|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨fun v hv => (abs_eq zero_le_one).mp hv, fun a b => ?_⟩
  rw [Real.volume_Icc, max_sub_min_eq_abs, show b - -a = a + b by ring]
