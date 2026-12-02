import OMAStatements.S_mo_239529

-- Problem: mo-239529
-- Upstream: formal-conjectures statements/mo-239529.lean (declaration OMA.S_mo_239529.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. f t = t^2 - t + 1; convexity gap is w(1-w)(t-s)^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239529.main := by
  have hf : ∀ t, OMA.S_mo_239529.f t = t ^ 2 - t + 1 := fun t => by
    unfold OMA.S_mo_239529.f; ring
  refine ⟨fun t => ?_, ?_, fun t s w hw hw1 => ?_⟩
  · rw [hf]; nlinarith [sq_nonneg (t - 1 / 2)]
  · rw [hf]; norm_num
  · rw [hf, hf, hf]
    nlinarith [mul_nonneg (mul_nonneg hw (sub_nonneg.2 hw1)) (sq_nonneg (t - s))]
