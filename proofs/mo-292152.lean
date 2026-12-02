import OMAStatements.S_mo_292152

-- Problem: mo-292152
-- Upstream: formal-conjectures statements/mo-292152.lean (declaration OMA.S_mo_292152.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a+b lies in the closure of {a,b}, so the closure is unchanged; frobeniusNumber_pair.
-/

theorem OMA.solution : type_of% @OMA.S_mo_292152.main := by
  intro a b hab ha hb
  have h := frobeniusNumber_pair hab ha hb
  have hc : AddSubmonoid.closure ({a, b, a + b} : Set ℕ) = AddSubmonoid.closure {a, b} := by
    apply le_antisymm
    · rw [AddSubmonoid.closure_le]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact AddSubmonoid.subset_closure (by simp)
      · exact AddSubmonoid.subset_closure (by simp)
      · exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (by simp))
          (AddSubmonoid.subset_closure (by simp))
    · apply AddSubmonoid.closure_mono
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp
  unfold FrobeniusNumber at h ⊢
  rw [hc]
  exact h
