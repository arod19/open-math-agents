import OMAStatements.S_mo_458625

-- Problem: mo-458625
-- Upstream: formal-conjectures statements/mo-458625.lean (declaration OMA.S_mo_458625.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Componentwise quaternion computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_458625.main := by
  intro i j
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (ext <;> simp [i, j, QuaternionAlgebra.mk_mul_mk])
    | (ext <;> simp [i, j])
    | (intro h; have := congrArg QuaternionAlgebra.imJ h; norm_num [j] at this)
