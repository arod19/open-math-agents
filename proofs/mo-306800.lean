import OMAStatements.S_mo_306800

-- Problem: mo-306800
-- Upstream: formal-conjectures statements/mo-306800.lean (declaration OMA.S_mo_306800.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the set is the ball of radius min r B; EuclideanSpace.volume_ball.
-/

theorem OMA.solution : type_of% @OMA.S_mo_306800.main := by
  intro n hn r B
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ < r ∧ ‖x‖ < B} = Metric.ball 0 (min r B) := by
    ext x; simp [lt_min_iff]
  rw [hs, EuclideanSpace.volume_ball, Fintype.card_fin]
