import OMAStatements.S_mo_310304

-- Problem: mo-310304
-- Upstream: formal-conjectures statements/mo-310304.lean (declaration OMA.S_mo_310304.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. LipschitzWith.comp_memLp and lipschitzWith_compLp.
-/

theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω _ μ K f hf h0
  exact ⟨fun u hu => hf.comp_memLp h0 hu, hf.lipschitzWith_compLp h0⟩
