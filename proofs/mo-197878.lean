import OMAStatements.S_mo_197878

-- Problem: mo-197878
-- Upstream: formal-conjectures statements/mo-197878.lean (declaration OMA.S_mo_197878.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. y = clamp of x to [r, L-r]; the ball around y stays in [0, L] and y - r >= 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_197878.main := by
  intro L r hr hL
  refine ⟨fun x hx => ⟨max r (min x (L - r)), ?_, ?_, ?_⟩, fun y hy hball => ?_⟩
  · rw [Set.mem_Icc] at hx ⊢
    exact ⟨le_trans hr (le_max_left _ _), max_le (by linarith) (le_trans (min_le_right _ _) (by linarith))⟩
  · intro z hz
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hz
    have h1 : r ≤ max r (min x (L - r)) := le_max_left _ _
    have h2 : max r (min x (L - r)) ≤ L - r := max_le (by linarith) (min_le_right _ _)
    rw [Set.mem_Icc]
    constructor <;> linarith [hz.1, hz.2]
  · rw [Set.mem_Icc] at hx
    rw [Real.dist_eq, abs_le]
    have hy1 : min x (L - r) ≤ max r (min x (L - r)) := le_max_right _ _
    have hy2 : max r (min x (L - r)) ≤ max r x := max_le_max le_rfl (min_le_left _ _)
    constructor
    · rcases max_cases r x with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
    · rcases min_cases x (L - r) with ⟨hm, _⟩ | ⟨hm, _⟩ <;> linarith
  · have hmem : y - r ∈ Set.Icc (0 : ℝ) L := hball (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      simp [abs_of_nonneg hr])
    rw [Set.mem_Icc] at hy hmem
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hy.1]
    linarith [hmem.1]
