import OMAStatements.S_mo_443967

-- Problem: mo-443967
-- Upstream: formal-conjectures statements/mo-443967.lean (declaration OMA.S_mo_443967.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The commutator subgroup lies in the kernel of any map to an abelian group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_443967.main := by
  intro G A _ _ χ g hg
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hg)
