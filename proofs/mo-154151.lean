import OMAStatements.S_mo_154151

-- Problem: mo-154151
-- Upstream: formal-conjectures statements/mo-154151.lean (declaration OMA.S_mo_154151.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. on the circle of length 2pi every distance is <= pi < eps; an empty union is not the whole circle.
-/

theorem OMA.solution : type_of% @OMA.S_mo_154151.main := by
  intro ε hε P
  constructor
  · intro h
    by_contra hP
    rw [Set.not_nonempty_iff_eq_empty] at hP
    subst hP
    simp at h
    exact Set.empty_ne_univ h
  · rintro ⟨p, hp⟩
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    refine ⟨p, hp, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have := AddCircle.norm_le_half_period (2 * Real.pi) (x := x - p) (by positivity)
    rw [abs_of_pos (by positivity)] at this
    linarith
