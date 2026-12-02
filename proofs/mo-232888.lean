import OMAStatements.S_mo_232888

-- Problem: mo-232888
-- Upstream: formal-conjectures statements/mo-232888.lean (declaration OMA.S_mo_232888.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. d/dy (u + eps v) = u' + eps v'; differentiate the product in eps at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232888.main := by
  intro u v x hu hv
  have hd : ∀ ε : ℝ, deriv (fun y => u y + ε * v y) x = deriv u x + ε * deriv v x := by
    intro ε
    exact (hu.hasDerivAt.add (hv.hasDerivAt.const_mul ε)).deriv
  simp_rw [hd]
  have h1 : HasDerivAt (fun ε : ℝ => u x + ε * v x) (v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v x)).const_add (u x)
  have h2 : HasDerivAt (fun ε : ℝ => deriv u x + ε * deriv v x) (deriv v x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (deriv v x)).const_add (deriv u x)
  exact (h1.mul h2).deriv.trans (by ring)
