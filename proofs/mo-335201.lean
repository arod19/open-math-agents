import OMAStatements.S_mo_335201

-- Problem: mo-335201
-- Upstream: formal-conjectures statements/mo-335201.lean (declaration OMA.S_mo_335201.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. ba (s x) b = ba (s x) b + ba (s x) b, and s is onto.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335201.main := by
  intro A B _ s d₀ d₁ ba bb h0 h1 hm hd a b
  have key : ba (s (d₀ a)) b = ba (s (d₀ a)) b + ba (s (d₀ a)) b := by
    calc ba (s (d₀ a)) b = s (bb (d₀ a) (d₀ b)) + s (bb (d₀ a) (d₁ b)) := hd _ _
      _ = ba (s (d₀ a)) (s (d₀ b)) + ba (s (d₀ a)) (s (d₁ b)) := by rw [hm, hm]
      _ = ba (s (d₀ a)) b + ba (s (d₀ a)) b := by rw [h0 b, h1 b]
  rw [h0 a] at key
  simpa using key
