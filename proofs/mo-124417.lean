import OMAStatements.S_mo_124417

-- Problem: mo-124417
-- Upstream: formal-conjectures statements/mo-124417.lean (declaration OMA.S_mo_124417.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The integers: 1/2 = k would give 2k = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨AddSubgroup.zmultiples 1, AddSubgroup.mem_zmultiples 1, ?_⟩
  intro h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : ((2 * k : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hk]
    norm_num
  have h3 : 2 * k = 1 := by exact_mod_cast h2
  omega
