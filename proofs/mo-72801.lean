import OMAStatements.S_mo_72801

-- Problem: mo-72801
-- Upstream: formal-conjectures statements/mo-72801.lean (declaration OMA.S_mo_72801.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. clear the denominators x1 - x2 and x2 - x1; ring.
-/

theorem OMA.solution : type_of% @OMA.S_mo_72801.main := by
  intro x₁ x₂ y₁ y₂ h1 h2
  have hD : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr h1
  have hD' : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  refine ⟨?_, ?_, ?_, ?_, sub_ne_zero.mpr h2⟩ <;> field_simp <;> ring
