import OMAStatements.S_mo_386620

-- Problem: mo-386620
-- Upstream: formal-conjectures statements/mo-386620.lean (declaration OMA.S_mo_386620.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. trace is cyclic; witness A = E12, B = E21, C = diag(1/2, -1/2, 0).
-/

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨fun A B C => ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold OMA.S_mo_386620.omega
    rw [sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub]
    have e1 := Matrix.trace_mul_cycle B C A
    have e2 := Matrix.trace_mul_cycle B A C
    have e3 := Matrix.trace_mul_cycle C B A
    linarith
  · unfold OMA.S_mo_386620.omega
    simp
  · unfold OMA.S_mo_386620.omega
    rw [sub_mul, Matrix.trace_sub]
    have e1 := Matrix.trace_mul_cycle A B A
    have e2 := Matrix.trace_mul_cycle B A A
    linarith
  · refine ⟨!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 1, 0, 0; 0, 0, 0],
      !![1/2, 0, 0; 0, -1/2, 0; 0, 0, 0], ?_, ?_, ?_, ?_⟩ <;>
    simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply] <;> norm_num
