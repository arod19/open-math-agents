import OMAStatements.S_mo_440451

-- Problem: mo-440451
-- Upstream: formal-conjectures statements/mo-440451.lean (declaration OMA.S_mo_440451.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Distinct integers differ by at least 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440451.main := by
  refine ⟨fun a b hab => ?_, fun a => by norm_num⟩
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    have : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    exact_mod_cast this
  linarith
