import OMAStatements.S_mo_286515

-- Problem: mo-286515
-- Upstream: formal-conjectures statements/mo-286515.lean (declaration OMA.S_mo_286515.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. intermediate value theorem: F,G are -1 at 1 and positive at 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · have hc : Continuous (OMA.S_mo_286515.F k) := by
      unfold OMA.S_mo_286515.F
      fun_prop
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ : (0 : ℝ) ∈ OMA.S_mo_286515.F k '' Set.Ioo 1 2 := by
      apply intermediate_value_Ioo (by norm_num) hc.continuousOn
      refine ⟨?_, ?_⟩
      · norm_num [OMA.S_mo_286515.F]
      · show (0 : ℝ) < 2 ^ (k + 3) - 2 * 2 ^ (k + 2) + 2 - 1
        have : (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) := by ring
        linarith
    exact ⟨x, h1, h2, hx⟩
  · have hc : Continuous (OMA.S_mo_286515.G k) := by
      unfold OMA.S_mo_286515.G
      fun_prop
    obtain ⟨x, ⟨h1, h2⟩, hx⟩ : (0 : ℝ) ∈ OMA.S_mo_286515.G k '' Set.Ioo 1 2 := by
      apply intermediate_value_Ioo (by norm_num) hc.continuousOn
      refine ⟨?_, ?_⟩
      · norm_num [OMA.S_mo_286515.G]
      · show (0 : ℝ) < 2 ^ (k + 4) - 2 * 2 ^ (k + 3) + 2 ^ (k + 2) - 1
        have e : (2 : ℝ) ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
        have h4 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
    exact ⟨x, h1, h2, hx⟩
