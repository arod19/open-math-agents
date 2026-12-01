import OMAStatements.S_mo_56400

-- Problem: mo-56400
-- Upstream: formal-conjectures statements/mo-56400.lean (declaration OMA.S_mo_56400.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Take L = C + 1, so C/L < 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  refine ⟨C + 1, by linarith, by simp, ?_⟩
  have h1 : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr (by linarith)
  have h2 : C / (C + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  show C / (C + 1) * Real.sqrt (C + 1) < Real.sqrt (C + 1)
  nlinarith
