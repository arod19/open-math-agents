import OMAStatements.S_mo_63949

-- Problem: mo-63949
-- Upstream: formal-conjectures statements/mo-63949.lean (declaration OMA.S_mo_63949.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. |z-p| equals z-p near x, so its derivative is 1 near x and the second derivative is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x hx
  have key : ∀ y : ℝ, p < y → deriv (fun z : ℝ => |z - p|) y = 1 := by
    intro y hy
    have he : (fun z : ℝ => |z - p|) =ᶠ[nhds y] fun z => z - p := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact abs_of_pos (sub_pos.mpr hz)
    rw [he.deriv_eq]
    simp
  refine ⟨key x hx, ?_⟩
  have he2 : deriv (fun z : ℝ => |z - p|) =ᶠ[nhds x] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact key y hy
  rw [he2.deriv_eq]
  simp
