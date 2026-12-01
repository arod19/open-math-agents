import OMAStatements.S_mo_236328

-- Problem: mo-236328
-- Upstream: formal-conjectures statements/mo-236328.lean (declaration OMA.S_mo_236328.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Binomial theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236328.main := by
  intro d x y
  rw [add_pow]
  exact Finset.sum_congr rfl (fun k _ => by ring)
