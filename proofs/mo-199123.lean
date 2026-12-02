import OMAStatements.S_mo_199123

-- Problem: mo-199123
-- Upstream: formal-conjectures statements/mo-199123.lean (declaration OMA.S_mo_199123.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if G is disconnected with u,v unreachable, every vertex is adjacent in the complement to u or v, and u~v there.
-/

theorem OMA.solution : type_of% @OMA.S_mo_199123.main := by
  intro V _ G
  by_cases hG : G.Connected
  · exact Or.inl hG
  right
  have hpre : ¬ G.Preconnected := fun h => hG (SimpleGraph.Connected.mk h)
  obtain ⟨u, v, huv⟩ : ∃ u v, ¬ G.Reachable u v := by
    simpa [SimpleGraph.Preconnected] using hpre
  have huv' : u ≠ v := by rintro rfl; exact huv (SimpleGraph.Reachable.refl _)
  have key : ∀ x, Gᶜ.Reachable x u := by
    intro x
    by_cases hxu : G.Reachable x u
    · have hxv : ¬ G.Reachable x v := fun h => huv (hxu.symm.trans h)
      have hne : x ≠ v := by rintro rfl; exact hxv (SimpleGraph.Reachable.refl _)
      have hadj : Gᶜ.Adj x v := by
        rw [SimpleGraph.compl_adj]; exact ⟨hne, fun h => hxv h.reachable⟩
      have hadj2 : Gᶜ.Adj v u := by
        rw [SimpleGraph.compl_adj]; exact ⟨huv'.symm, fun h => huv h.reachable.symm⟩
      exact hadj.reachable.trans hadj2.reachable
    · by_cases hx : x = u
      · subst hx; exact SimpleGraph.Reachable.refl _
      · have hadj : Gᶜ.Adj x u := by
          rw [SimpleGraph.compl_adj]; exact ⟨hx, fun h => hxu h.reachable⟩
        exact hadj.reachable
  exact SimpleGraph.Connected.mk (fun x y => (key x).trans (key y).symm)
