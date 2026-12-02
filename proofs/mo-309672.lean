import OMAStatements.S_mo_309672

-- Problem: mo-309672
-- Upstream: formal-conjectures statements/mo-309672.lean (declaration OMA.S_mo_309672.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the midpoint of a and f a is a fixed point: f((a + f a)/2) = (f a + a)/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hmap hinv hmid
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hmap a ha
  refine ⟨(a + f a) / 2, ⟨by linarith [hfa.1], by linarith [hfa.2]⟩, ?_⟩
  rw [hmid a ha (f a) hfa, hinv a ha]
  ring
