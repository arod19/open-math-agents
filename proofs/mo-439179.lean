import OMAStatements.S_mo_439179

-- Problem: mo-439179
-- Upstream: formal-conjectures statements/mo-439179.lean (declaration OMA.S_mo_439179.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a finite metric space is discrete: radius = min distance to other points; the diameter of a singleton is 0 and 0^p = 0 for p > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439179.main := by
  intro X _ _ f hf
  classical
  have hdisc : ∀ x : X, ∃ r > 0, Metric.ball x r = {x} := by
    intro x
    by_cases h : (Finset.univ.erase x).Nonempty
    · have hpos : 0 < (Finset.univ.erase x).inf' h (fun y => dist x y) := by
        rw [Finset.lt_inf'_iff]
        intro y hy
        exact dist_pos.mpr (Ne.symm (Finset.ne_of_mem_erase hy))
      refine ⟨_, hpos, ?_⟩
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        have := Finset.inf'_le (fun y => dist x y) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩)
        rw [dist_comm] at hy
        linarith
      · rintro rfl
        rw [dist_self]
        exact hpos
    · refine ⟨1, one_pos, ?_⟩
      ext y
      simp only [Metric.mem_ball, Set.mem_singleton_iff]
      constructor
      · intro _
        by_contra hne
        exact h ⟨y, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ y⟩⟩
      · rintro rfl
        rw [dist_self]
        exact one_pos
  choose r hr hb using hdisc
  refine ⟨r, fun x => ⟨hr x, hb x⟩, ?_⟩
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [hb x, Metric.diam_singleton]
  exact Real.zero_rpow (hf x).ne'
