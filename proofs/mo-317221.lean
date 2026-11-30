import OMAStatements.S_mo_317221

-- Problem: mo-317221
-- Upstream: formal-conjectures statements/mo-317221.lean (declaration OMA.S_mo_317221.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. The last step rises by at most 1 from a value at most L.
-/

theorem OMA.solution : type_of% @OMA.S_mo_317221.main := by
  intro s L n hL h0 hstep hprev hcross
  cases n with
  | zero => omega
  | succ m =>
    have h1 := hstep m
    have h2 := hprev m (by omega)
    omega
