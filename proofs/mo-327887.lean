import OMAStatements.S_mo_327887

-- Problem: mo-327887
-- Upstream: formal-conjectures statements/mo-327887.lean (declaration OMA.S_mo_327887.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Near y = 1, |1 - y| = -4 log (displayed y - exp (-(1 + y)/4)); abs is not differentiable at 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have hev : (fun y : ℝ => |1 - y|) =ᶠ[nhds 1]
      (fun y : ℝ => -4 * Real.log (OMA.S_mo_327887.displayed y - Real.exp (-(1 + y) / 4))) := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 1 by norm_num)] with y hy
    have : |1 + y| = 1 + y := abs_of_pos (by linarith)
    simp only [OMA.S_mo_327887.displayed, this, add_sub_cancel_right, Real.log_exp]
    ring
  have hd : DifferentiableAt ℝ
      (fun y : ℝ => -4 * Real.log (OMA.S_mo_327887.displayed y - Real.exp (-(1 + y) / 4))) 1 := by
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.log
    · exact h.sub (by fun_prop)
    · norm_num [OMA.S_mo_327887.displayed]
  have habs : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) 1 := hd.congr_of_eventuallyEq hev
  have hc : DifferentiableAt ℝ (fun t : ℝ => 1 - t) 0 := by fun_prop
  have habs' : DifferentiableAt ℝ (fun y : ℝ => |1 - y|) (1 - 0) := by simpa using habs
  have h0 := habs'.comp 0 hc
  apply not_differentiableAt_abs_zero
  simpa [Function.comp_def] using h0
