import OMAStatements.S_mo_235586

-- Problem: mo-235586
-- Upstream: formal-conjectures statements/mo-235586.lean (declaration OMA.S_mo_235586.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. x = 1, y = 0 gives a in Z; conversely a(x-y) = k n.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235586.main := by
  intro a b
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h 1 0 ⟨1, by norm_num⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨k, rfl⟩ x y ⟨n, hn⟩
    exact ⟨k * n, by push_cast; rw [← hn]; ring⟩
