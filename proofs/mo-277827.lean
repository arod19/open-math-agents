import OMAStatements.S_mo_277827

-- Problem: mo-277827
-- Upstream: formal-conjectures statements/mo-277827.lean (declaration OMA.S_mo_277827.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Factor out exp(-t c) and use the Gaussian integral.
-/

theorem OMA.solution : type_of% @OMA.S_mo_277827.main := by
  intro t c ht
  have e : (fun x : ℝ => Real.exp (-t * (x ^ 2 + c))) =
      fun x => Real.exp (-t * c) * Real.exp (-t * x ^ 2) := by
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e, MeasureTheory.integral_const_mul, integral_gaussian]
