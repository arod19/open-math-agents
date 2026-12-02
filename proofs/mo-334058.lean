import OMAStatements.S_mo_334058

-- Problem: mo-334058
-- Upstream: formal-conjectures statements/mo-334058.lean (declaration OMA.S_mo_334058.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. constants: memLp_const_iff, and Lebesgue measure of R is infinite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_334058.main := by
  refine ⟨fun x => by simp, (MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)).mpr (Or.inl rfl), ?_⟩
  rw [MeasureTheory.memLp_const_iff (by norm_num) (by norm_num)]
  simp
