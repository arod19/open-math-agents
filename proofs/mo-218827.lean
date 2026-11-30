import OMAStatements.S_mo_218827

-- Problem: mo-218827
-- Upstream: formal-conjectures statements/mo-218827.lean (declaration OMA.S_mo_218827.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Sum parity equals length parity, so a zero sum needs even length.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  have par : ∀ steps : List (ℤ × ℤ), (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      (steps.map (fun v => v.1+v.2)).sum % 2 = (steps.length : ℤ) % 2 := by
    intro steps
    induction steps with
    | nil => intro _; simp
    | cons v l ih =>
      intro h
      have hv := h v (by simp)
      have ih' := ih (fun w hw => h w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      rcases hv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  intro steps h hsum
  have := par steps h
  rw [hsum] at this
  omega
