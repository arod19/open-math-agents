import OMAStatements.S_mo_226692

-- Problem: mo-226692
-- Upstream: formal-conjectures statements/mo-226692.lean (declaration OMA.S_mo_226692.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The index of K divides the index of H, which is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226692.main := by
  intro G _ H K _ h
  have hd := Subgroup.index_dvd_of_le h
  exact ⟨hd, Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero) hd⟩
