import OMAStatements.S_mo_362652

-- Problem: mo-362652
-- Upstream: formal-conjectures statements/mo-362652.lean (declaration OMA.S_mo_362652.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. finite check per vertex; k = j - i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_362652.main := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ⟨j - i, by rw [add_sub_cancel], by rw [add_sub_cancel]⟩⟩
  · fin_cases i <;> simp [OMA.S_mo_362652.vertex, OMA.S_mo_362652.turn] <;> norm_num
  · fin_cases i <;> simp [OMA.S_mo_362652.vertex, OMA.S_mo_362652.turn, OMA.S_mo_362652.edge] <;> norm_num
