import OMAStatements.S_mse_2271294

-- Problem: mse-2271294
-- Upstream: formal-conjectures statements/mse-2271294.lean (declaration OMA.S_mse_2271294.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. if v comes before u, reverse the tour: with symmetric D the reversed tour has the same cost.
-/

namespace OMA.P_mse_2271294

theorem cost_append {V : Type} (D : V → V → ℝ) (f y : V) : ∀ (x : V) (ys : List V),
    OMA.S_mse_2271294.cost D f x (ys ++ [y]) = OMA.S_mse_2271294.cost D y x ys + D y f := by
  intro x ys
  induction ys generalizing x with
  | nil => simp [OMA.S_mse_2271294.cost]
  | cons z zs ih =>
    simp only [List.cons_append, OMA.S_mse_2271294.cost, ih]
    ring

theorem cost_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) : ∀ (x f : V) (ys : List V),
    OMA.S_mse_2271294.cost D f x ys.reverse = OMA.S_mse_2271294.cost D x f ys := by
  intro x f ys
  induction ys generalizing x f with
  | nil =>
    simp only [List.reverse_nil, OMA.S_mse_2271294.cost]
    exact hs x f
  | cons y ys ih =>
    rw [List.reverse_cons, cost_append, ih]
    simp only [OMA.S_mse_2271294.cost]
    rw [hs y f]
    ring

end OMA.P_mse_2271294

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hu
  rw [List.mem_append, List.mem_cons] at hv
  rcases hv with hvs | rfl | hvt
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hvs
    refine ⟨((a ++ v :: b) ++ u :: t).reverse, List.reverse_perm _, ⟨t.reverse, b.reverse, a.reverse, by simp⟩,
      OMA.P_mse_2271294.cost_reverse D hs depot depot _⟩
  · exact absurd rfl hne
  · obtain ⟨b, c, rfl⟩ := List.append_of_mem hvt
    exact ⟨_, List.Perm.refl _, ⟨s, b, c, rfl⟩, rfl⟩
