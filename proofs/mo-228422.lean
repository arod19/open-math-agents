import OMAStatements.S_mo_228422

-- Problem: mo-228422
-- Upstream: formal-conjectures statements/mo-228422.lean (declaration OMA.S_mo_228422.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. pointwise case split on a g, a h; a(gh) = (a g == a h); H is commutative.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G H _ _ a f ha
  have key : ∀ (x y : Bool) (F A B : H),
      (F = (if y then A else A⁻¹) * (if x then B else B⁻¹)) ↔
      ((if (x == y) then F else F⁻¹) = (if x then A else A⁻¹) * (if y then B else B⁻¹)) := by
    intro x y F A B
    cases x <;> cases y <;> simp <;>
      first
      | exact Iff.rfl
      | (constructor <;> intro e <;>
          first
          | (rw [e]; simp [mul_comm])
          | (rw [← inv_inv F, e]; simp [mul_comm]))
      | (constructor <;> intro e <;> rw [e] <;> exact mul_comm _ _)
  constructor
  · intro H' g h
    rw [ha]
    exact (key (a g) (a h) _ _ _).mp (H' g h)
  · intro H' g h
    refine (key (a g) (a h) _ _ _).mpr ?_
    rw [← ha]
    exact H' g h
