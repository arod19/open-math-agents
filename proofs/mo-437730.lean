import OMAStatements.S_mo_437730

-- Problem: mo-437730
-- Upstream: formal-conjectures statements/mo-437730.lean (declaration OMA.S_mo_437730.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. a directed union of convex hulls is convex, so it contains the hull of the union.
-/

theorem OMA.solution : type_of% @OMA.S_mo_437730.main := by
  intro d A hA
  apply le_antisymm
  · exact Set.iUnion_subset fun n => convexHull_mono (Set.subset_iUnion A n)
  · apply convexHull_min (Set.iUnion_mono fun n => subset_convexHull ℝ (A n))
    exact Directed.convex_iUnion (Monotone.directed_le fun m n h => convexHull_mono (hA h))
      fun n => convex_convexHull ℝ _
