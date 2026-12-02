import OMAStatements.S_mo_464686

-- Problem: mo-464686
-- Upstream: formal-conjectures statements/mo-464686.lean (declaration OMA.S_mo_464686.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. every factor is a swap, so the sign is (-1)^length (Equiv.Perm.sign_prod_list_swap).
-/

theorem OMA.solution : type_of% @OMA.S_mo_464686.main := by
  intro n l hl
  rw [Equiv.Perm.sign_prod_list_swap, List.length_map]
  intro g hg
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
  exact ⟨p.1, p.2, hl p hp, rfl⟩
