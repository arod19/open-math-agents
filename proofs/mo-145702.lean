import OMAStatements.S_mo_145702

-- Problem: mo-145702
-- Upstream: formal-conjectures statements/mo-145702.lean (declaration OMA.S_mo_145702.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The sum has zero derivative, so it is constant.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hd : ∀ s, HasDerivAt (fun t => y t + z t + x t) 0 s := fun s =>
    (((hy s).add (hz s)).add (hx s)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
