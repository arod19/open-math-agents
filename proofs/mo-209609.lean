import OMAStatements.S_mo_209609

-- Problem: mo-209609
-- Upstream: formal-conjectures statements/mo-209609.lean (declaration OMA.S_mo_209609.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The derivative of k t is k, and the right side simplifies to k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_209609.main := by
  intro k a b y hk hy
  have hd : HasDerivAt (fun t : ℝ => k * t) k y := by simpa using (hasDerivAt_id' y).const_mul k
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  first | (field_simp; ring) | field_simp
