import OMAStatements.S_mo_181824

-- Problem: mo-181824
-- Upstream: formal-conjectures statements/mo-181824.lean (declaration OMA.S_mo_181824.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take x = +-(a - b)/|a - b|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_181824.main := by
  intro a b hab
  have key : ∀ x, (inner ℝ a x > inner ℝ b x ↔ 0 < inner ℝ (a - b) x) := by
    intro x; rw [inner_sub_left]; constructor <;> intro h <;> linarith
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hr : 0 < ‖a - b‖ := norm_pos_iff.mpr hd
  have hin : 0 < inner ℝ (a - b) ((‖a - b‖⁻¹ : ℝ) • (a - b)) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos (inv_pos.mpr hr) (pow_pos hr 2)
  refine ⟨key, ⟨(‖a - b‖⁻¹ : ℝ) • (a - b), norm_smul_inv_norm hd, (key _).2 hin⟩,
    ⟨-((‖a - b‖⁻¹ : ℝ) • (a - b)), by rw [norm_neg]; exact norm_smul_inv_norm hd, ?_⟩⟩
  have := (key _).2 hin
  rw [inner_neg_right, inner_neg_right]
  linarith
