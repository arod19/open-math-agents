import OMAStatements.S_mo_445167

-- Problem: mo-445167
-- Upstream: formal-conjectures statements/mo-445167.lean (declaration OMA.S_mo_445167.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. det of a 1x1 matrix is its entry; an ideal containing a unit is the whole ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445167.main := by
  intro I
  simp only [Matrix.det_fin_one_of]
  constructor
  · rintro ⟨v, hv, h | h⟩
    · exact Ideal.eq_top_of_isUnit_mem I hv (by rw [h]; exact isUnit_one)
    · exact Ideal.eq_top_of_isUnit_mem I hv (by rw [h]; exact isUnit_one.neg)
  · rintro rfl
    exact ⟨1, Submodule.mem_top, Or.inl rfl⟩
