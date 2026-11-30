import OMAStatements.S_mo_126161

-- Problem: mo-126161
-- Upstream: formal-conjectures statements/mo-126161.lean (declaration OMA.S_mo_126161.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. points [1,m] x [1,n]: (2n+1)m + (2m+1)n < (2m+1)(2n+1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, by simp, ?_⟩
  intro z hz
  simp only [Finset.mem_product, Finset.mem_Icc] at hz
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  refine ⟨by omega, by omega, by nlinarith⟩
