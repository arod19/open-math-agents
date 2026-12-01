import OMAStatements.S_mo_108364

-- Problem: mo-108364
-- Upstream: formal-conjectures statements/mo-108364.lean (declaration OMA.S_mo_108364.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Each step changes the coordinate sum by an odd amount; induction on the list.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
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
