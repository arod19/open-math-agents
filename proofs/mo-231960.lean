import OMAStatements.S_mo_231960

-- Problem: mo-231960
-- Upstream: formal-conjectures statements/mo-231960.lean (declaration OMA.S_mo_231960.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. unfold min and split all cases; each is linear arithmetic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231960.main := by
  intro T a b c hT hb hc
  simp only [min_def]
  split_ifs <;> linarith
