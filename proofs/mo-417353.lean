import OMAStatements.S_mo_417353

-- Problem: mo-417353
-- Upstream: formal-conjectures statements/mo-417353.lean (declaration OMA.S_mo_417353.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. 0 <= fract x < 1 gives the bound; x = 0 shows 1/2 is needed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_417353.main := by
  refine ⟨fun x => ?_, fun c hc => ?_⟩
  · rw [abs_le]; constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]
  · have := hc 0 le_rfl zero_le_one
    rw [Int.fract_zero, zero_sub, abs_neg, abs_of_pos (by norm_num)] at this
    exact this
