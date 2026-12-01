import OMAStatements.S_mo_282120

-- Problem: mo-282120
-- Upstream: formal-conjectures statements/mo-282120.lean (declaration OMA.S_mo_282120.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Associativity and central commutators by ring on triples over ZMod 2; the commutator has zero first two coordinates (checked case by case); identities, inverses and fourth powers by 8-case decide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282120.main := by
  refine ⟨fun x y z => ?_, fun x => ?_, fun x y z => ?_, fun x => ?_, ⟨(1, 0, 0), (0, 1, 0), by decide⟩⟩
  · obtain ⟨a, b, c⟩ := x
    obtain ⟨d, e, f⟩ := y
    obtain ⟨g, h, k⟩ := z
    simp only [OMA.S_mo_282120.mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨a, b, c⟩ := x
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · have h1 : (OMA.S_mo_282120.comm x y).1 = 0 := by
      obtain ⟨a, b, c⟩ := x
      obtain ⟨d, e, f⟩ := y
      simp only [OMA.S_mo_282120.comm, OMA.S_mo_282120.mul, OMA.S_mo_282120.inv]
      fin_cases a <;> fin_cases d <;> decide
    have h2 : (OMA.S_mo_282120.comm x y).2.1 = 0 := by
      obtain ⟨a, b, c⟩ := x
      obtain ⟨d, e, f⟩ := y
      simp only [OMA.S_mo_282120.comm, OMA.S_mo_282120.mul, OMA.S_mo_282120.inv]
      fin_cases b <;> fin_cases e <;> decide
    generalize OMA.S_mo_282120.comm x y = w at h1 h2 ⊢
    obtain ⟨c1, c2, c3⟩ := w
    obtain ⟨g, h, k⟩ := z
    simp only at h1 h2
    subst h1
    subst h2
    simp only [OMA.S_mo_282120.mul, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · obtain ⟨a, b, c⟩ := x
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
