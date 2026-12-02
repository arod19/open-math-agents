import OMAStatements.S_mo_232327

-- Problem: mo-232327
-- Upstream: formal-conjectures statements/mo-232327.lean (declaration OMA.S_mo_232327.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. y = +-1 handles the first part; y = -x gives x y = -1 < p.
-/

theorem OMA.solution : type_of% @OMA.S_mo_232327.main := by
  intro p hp hp1
  have sq1 : ∀ y : ℝ, y ^ 2 = 1 → y = 1 ∨ y = -1 := fun y hy => by
    have : (y - 1) * (y + 1) = 0 := by linear_combination hy
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  refine ⟨fun y hy => ?_, fun x hx => ⟨-x, by rw [neg_sq]; exact hx, ?_⟩⟩
  · rcases sq1 y hy with rfl | rfl
    · left; linarith
    · right; linarith
  · rw [not_le]; nlinarith
