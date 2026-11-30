import OMAStatements.S_mo_335989

-- Problem: mo-335989
-- Upstream: formal-conjectures statements/mo-335989.lean (declaration OMA.S_mo_335989.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Every block sum of positive numbers over a nonempty block is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335989.main := by
  intro L K blocks hb x hx
  rw [Finset.filter_true_of_mem (fun i _ => (Finset.sum_pos (fun j _ => hx j) (hb i)).ne'), Finset.card_univ,
    Fintype.card_fin]
