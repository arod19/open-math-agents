import OMAStatements.S_mo_263535

-- Problem: mo-263535
-- Upstream: formal-conjectures statements/mo-263535.lean (declaration OMA.S_mo_263535.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. handshake: 3n = 2|E|.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263535.main := by
  intro n G _ h
  have hs := G.sum_degrees_eq_twice_card_edges
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  rw [Nat.even_iff]
  omega
