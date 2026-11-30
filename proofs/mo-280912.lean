import OMAStatements.S_mo_280912

-- Problem: mo-280912
-- Upstream: formal-conjectures statements/mo-280912.lean (declaration OMA.S_mo_280912.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. evaluate every sum over Fin 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_280912.main := by
  refine ⟨fun x y => ⟨by norm_num [OMA.S_mo_280912.p], by unfold OMA.S_mo_280912.q; split_ifs <;> norm_num⟩,
    ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, OMA.S_mo_280912.p, OMA.S_mo_280912.q, OMA.S_mo_280912.pm, OMA.S_mo_280912.qm] <;>
    norm_num [abs_of_pos, abs_of_neg]
