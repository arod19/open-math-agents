import OMAStatements.S_mo_346449

-- Problem: mo-346449
-- Upstream: formal-conjectures statements/mo-346449.lean (declaration OMA.S_mo_346449.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. b^2/a <= a iff b^2 <= a^2 iff |b| <= a; the root identity follows from sqrt^2 = a^2+4b^2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro a b ha hb
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ ha, ← sq, sq_le_sq, abs_of_pos ha]
  · dsimp only
    have hr : Real.sqrt (a ^ 2 + 4 * b ^ 2) ^ 2 = a ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
    have hb2 : 0 < b ^ 2 := by positivity
    have hlt : a < Real.sqrt (a ^ 2 + 4 * b ^ 2) := by
      rw [Real.lt_sqrt ha.le]; linarith
    exact ⟨by linarith, by linear_combination hr / 4⟩
