import OMAStatements.S_mo_168474

-- Problem: mo-168474
-- Upstream: formal-conjectures statements/mo-168474.lean (declaration OMA.S_mo_168474.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. v = e_0 - e_1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  have hab : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨Pi.single (⟨0, by omega⟩ : Fin n) 1 - Pi.single ⟨1, by omega⟩ 1, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp [Pi.single_apply, hab] at this
  · intro i
    simp only [Pi.sub_apply, Pi.single_apply]
    by_cases h1 : i = ⟨0, by omega⟩ <;> by_cases h2 : i = ⟨1, by omega⟩ <;> simp_all
  · intro i
    simp [Finset.sum_sub_distrib]
