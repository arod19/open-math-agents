import OMAStatements.S_mo_360350

-- Problem: mo-360350
-- Upstream: formal-conjectures statements/mo-360350.lean (declaration OMA.S_mo_360350.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Include A as coordinate 0 and project back.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360350.main := by
  intro A _ k
  refine ⟨LinearMap.single A (fun _ : Fin (k + 1) => A) 0, LinearMap.proj 0, ?_⟩
  ext x
  simp
