import OMAStatements.S_mo_335417

-- Problem: mo-335417
-- Upstream: formal-conjectures statements/mo-335417.lean (declaration OMA.S_mo_335417.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. D is an integer, so |D|/2 has the form k/2 and 3|D| = 2 is impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335417.main := by
  intro n x y next D
  refine ⟨⟨|D|, by simp⟩, fun h => ?_⟩
  have h1 : ((|D| : ℤ) : ℚ) * 3 = 2 := by push_cast; linarith
  have h2 : |D| * 3 = 2 := by exact_mod_cast h1
  omega
