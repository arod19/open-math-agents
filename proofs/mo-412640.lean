import OMAStatements.S_mo_412640

-- Problem: mo-412640
-- Upstream: formal-conjectures statements/mo-412640.lean (declaration OMA.S_mo_412640.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. the integral is cos x - cos(x+L), at most 2 in absolute value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  rw [intervalIntegral.integral_comp_add_left Real.sin x, integral_sin, abs_div, abs_of_pos hL]
  gcongr
  have h1 := Real.neg_one_le_cos (x + 0)
  have h2 := Real.cos_le_one (x + 0)
  have h3 := Real.neg_one_le_cos (x + L)
  have h4 := Real.cos_le_one (x + L)
  rw [abs_le]
  constructor <;> linarith
