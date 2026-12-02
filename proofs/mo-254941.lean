import OMAStatements.S_mo_254941

-- Problem: mo-254941
-- Upstream: formal-conjectures statements/mo-254941.lean (declaration OMA.S_mo_254941.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. expand the Laguerre sums for n = 0, 1, 2 with choose(m,2) = m(m-1)/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_254941.main := by
  intro a ha
  have h0 : OMA.S_mo_254941.laguerre a 0 1 = 1 := by simp [OMA.S_mo_254941.laguerre]
  have h1 : OMA.S_mo_254941.laguerre a 1 1 = a := by
    simp [OMA.S_mo_254941.laguerre, Finset.sum_range_succ] <;> push_cast <;> ring
  have h2 : OMA.S_mo_254941.laguerre a 2 1 = ((a : ℝ) ^ 2 + a - 1) / 2 := by
    simp [OMA.S_mo_254941.laguerre, Finset.sum_range_succ, Nat.cast_choose_two] <;> push_cast <;> ring
  refine ⟨h0, h1, h2, ?_⟩
  rw [h1, h2]
  have : (a : ℝ) ≠ 0 := by positivity
  field_simp
