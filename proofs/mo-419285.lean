import OMAStatements.S_mo_419285

-- Problem: mo-419285
-- Upstream: formal-conjectures statements/mo-419285.lean (declaration OMA.S_mo_419285.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. deriv (f^2) = 2 f f' everywhere; product rule at x.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419285.main := by
  intro f hf x b hb
  have hfun : deriv (fun s => (f s) ^ 2) = fun t => 2 * f t * deriv f t := by
    funext t
    have e : HasDerivAt (fun s => f s ^ 2) _ t := (hf t).hasDerivAt.pow 2
    rw [e.deriv]
    first | ring | (norm_num; ring) | norm_num | (simp; ring) | simp
  refine ⟨?_, by ring⟩
  rw [hfun]
  exact (((hf x).hasDerivAt.const_mul 2).mul hb).congr_deriv (by ring)
