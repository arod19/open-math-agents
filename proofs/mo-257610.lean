import OMAStatements.S_mo_257610

-- Problem: mo-257610
-- Upstream: formal-conjectures statements/mo-257610.lean (declaration OMA.S_mo_257610.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. C[X] is a domain; evaluation is onto a field; X - z is in the kernel and nonzero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_257610.main := by
  refine ⟨Ideal.bot_prime, fun z => ⟨RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨Polynomial.C c, by simp⟩), ?_⟩⟩
  intro h
  have hm : (Polynomial.X - Polynomial.C z) ∈ RingHom.ker (Polynomial.evalRingHom z) := by
    simp [RingHom.mem_ker]
  rw [← h, Ideal.mem_bot] at hm
  exact Polynomial.X_sub_C_ne_zero z hm
