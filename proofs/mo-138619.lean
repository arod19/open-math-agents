import OMAStatements.S_mo_138619

-- Problem: mo-138619
-- Upstream: formal-conjectures statements/mo-138619.lean (declaration OMA.S_mo_138619.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. e^(2 pi i k) = 1, so P n 0 = P n 1; limits are unique.
-/

theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro a S P
  have h : ∀ n, P n 0 = P n 1 := by
    intro n
    simp only [P]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, Complex.exp_zero,
      Complex.exp_int_mul_two_pi_mul_I]
  refine ⟨h, fun f hf => ?_⟩
  have h0 := hf 0
  have h1 := hf 1
  have e : (fun n => P n 0) = fun n => P n 1 := funext h
  rw [e] at h0
  exact tendsto_nhds_unique h0 h1
