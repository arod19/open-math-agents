import OMAStatements.S_mo_435364

-- Problem: mo-435364
-- Upstream: formal-conjectures statements/mo-435364.lean (declaration OMA.S_mo_435364.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the set of x with f_n x -> 0 is closed under +, 0, - since each f_n is additive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435364.main := by
  intro A _ _ _ f
  let H : AddSubgroup A :=
    { carrier := {x | Filter.Tendsto (fun n => f n x) Filter.atTop (nhds 0)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        simpa using ha.add hb
      zero_mem' := by
        simp only [Set.mem_setOf_eq, map_zero]
        exact tendsto_const_nhds
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq, map_neg] at *
        simpa using ha.neg }
  exact ⟨H, fun x => Iff.rfl⟩
