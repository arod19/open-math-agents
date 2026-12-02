import OMAStatements.S_mo_248252

-- Problem: mo-248252
-- Upstream: formal-conjectures statements/mo-248252.lean (declaration OMA.S_mo_248252.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the quotient is c + d x^(b-a), and x^(b-a) tends to 0 as x -> 0+.
-/

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro a b c d hab
  have hq : 0 < b - a := by linarith
  have h1 : Filter.Tendsto (fun x : ℝ => c + d * x ^ (b - a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds c) := by
    have : Filter.Tendsto (fun x : ℝ => x ^ (b - a)) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ (b - a))) :=
      ((Real.continuousAt_rpow_const 0 (b - a) (Or.inr hq.le)).tendsto).mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hq.ne'] at this
    simpa using (this.const_mul d).const_add c
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx' a
  simp only [Real.rpow_eq_pow]
  rw [Real.rpow_sub hx']
  field_simp
