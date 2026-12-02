import OMAStatements.S_mo_109906

-- Problem: mo-109906
-- Upstream: formal-conjectures statements/mo-109906.lean (declaration OMA.S_mo_109906.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. separable means p' is nonzero at every root; take the minimum of |p'| over the finitely many roots.
-/

theorem OMA.solution : type_of% @OMA.S_mo_109906.main := by
  intro p hp
  classical
  have hpos : ∀ z ∈ p.roots.toFinset, 0 < ‖p.derivative.eval z‖ := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at hz
    rw [norm_pos_iff]
    intro h0
    exact (Polynomial.Separable.eval₂_derivative_ne_zero (RingHom.id ℂ) hp hz.2) h0
  by_cases hne : p.roots.toFinset.Nonempty
  · refine ⟨p.roots.toFinset.inf' hne (fun z => ‖p.derivative.eval z‖), ?_, fun z hz => Finset.inf'_le _ hz⟩
    rw [Finset.lt_inf'_iff]
    exact hpos
  · refine ⟨1, one_pos, fun z hz => absurd ⟨z, hz⟩ hne⟩
