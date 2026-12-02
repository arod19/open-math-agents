import OMAStatements.S_mo_201827

-- Problem: mo-201827
-- Upstream: formal-conjectures statements/mo-201827.lean (declaration OMA.S_mo_201827.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. write each |.| + s <= c as a pair of linear inequalities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  have e : ∀ y c : ℝ, |y| + s ≤ c ↔ -(c - s) ≤ y ∧ y ≤ c - s := fun y c => by
    rw [← abs_le]; constructor <;> intro <;> linarith
  rw [e, e, e]
  constructor
  · rintro ⟨⟨a1, a2⟩, b1, b2⟩
    constructor <;> linarith
  · rintro ⟨a1, a2⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
