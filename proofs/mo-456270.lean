import OMAStatements.S_mo_456270

-- Problem: mo-456270
-- Upstream: formal-conjectures statements/mo-456270.lean (declaration OMA.S_mo_456270.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Derivative of 1 + t^2; take delta = 1/(2K + 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_456270.main := by
  refine ⟨fun x => ?_, fun K hK => ⟨1 / (2 * K + 1), by positivity, fun x hx => ?_⟩⟩
  · exact ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by first | ring | (simp; ring) | simp)
  · rw [abs_mul, abs_neg, abs_two, abs_of_pos (by positivity : (0:ℝ) < 1 + x ^ 2)]
    have h1 : |x| * (2 * K + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hx
    nlinarith [abs_nonneg x, sq_nonneg x]
